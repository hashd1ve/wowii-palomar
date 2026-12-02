module

public import Mathlib

@[expose] public section

/-!
# Written on the Wall II, Conjecture 431a is false: proof

WOWII Conjecture 431a of Graffiti.pc (E. DeLaViña, *Written on the Wall II*), announced on
8 December 2010, states: "Let G be a connected graph on n > 3 vertices and D the set of
vertices of degree two of G. Then i(G) ≤ residue(G) + peN(N(D)) + |Tmin(G)|."

This file proves the two statements of `WOWII431a/Challenge.lean` with the graph
`I?bnVrwyW` (graph6) on ten vertices. The definitions and statements are repeated verbatim
from that file. The counterexample and its minimality are due to the AI Village Graffiti
verification worklog, §7ay (2026).

The definitions in namespace `SimpleGraph` are copied from Formal Conjectures (Apache-2.0),
`FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Domination.lean`, `Residue.lean` and
`Degrees.lean`, at commit `9870f42b191eef34b172f7f9da2e9c5ac23e771a`. Only docstrings, the
placement of instance arguments and the proofs used for the termination of `residueAux` were
changed; the proofs avoid tactics that create module-private auxiliary lemmas, so that the
Challenge and Solution copies are identical constants. The definitions and theorems in namespace
`WrittenOnTheWallII.GraphConjecture431a` have the same names and statements as in
`FormalConjectures/WrittenOnTheWallII/GraphConjecture431a.lean` of
google-deepmind/formal-conjectures pull request 8315.
-/

namespace SimpleGraph

variable {α : Type*} {G : SimpleGraph α}

/-- A set `D` is a dominating set for `G` if every vertex of `G` is either in
`D` or adjacent to a vertex of `D`. -/
def IsDominating (G : SimpleGraph α) (D : Set α) : Prop :=
  ∀ v, v ∈ D ∨ ∃ w ∈ D, G.Adj v w

/-- An `n`-independent dominating set is an independent set with `n` vertices that is also a
dominating set. -/
@[mk_iff]
structure IsNIndepDominatingSet (n : ℕ) (D : Finset α) : Prop where
  isIndep : G.IsIndepSet D
  isDominating : G.IsDominating D
  card_eq : D.card = n

/-- The independent domination number `i(G)`: the minimum size of an independent dominating
set. -/
noncomputable def indepDominationNumber (G : SimpleGraph α) : ℕ :=
  sInf {n | ∃ D : Finset α, G.IsNIndepDominatingSet n D}

/--
Helper function: Performs one step of the Havel-Hakimi reduction on a degree sequence.
Assumes the input list `s` is sorted descending.
Removes the first element `d`, decrements the next `d` elements by 1, and re-sorts the list
descending.
-/
def havelHakimiStep (s : List ℕ) : List ℕ :=
  match s with
  | [] => []
  | d :: rest =>
    -- Split the rest into the part to decrement (first d elements) and the remaining part.
    let (to_decrement, remaining) := rest.splitAt d
    -- Decrement the elements
    let decremented := to_decrement.map (· - 1)
    -- Combine and re-sort descending.
    (decremented ++ remaining).mergeSort (· ≥ ·)

/-- `havelHakimiStep` drops the length of a nonempty list by exactly one. This is the
termination measure for `residueAux`. -/
theorem havelHakimiStep_length_cons (d : ℕ) (rest : List ℕ) :
    (havelHakimiStep (d :: rest)).length = rest.length := by
  rw [havelHakimiStep, List.splitAt_eq, List.length_mergeSort, List.length_append,
    List.length_map, ← List.length_append, List.take_append_drop]

/--
Auxiliary function to calculate the residue recursively.
Applies Havel-Hakimi steps until the sequence consists only of zeros or is empty.
-/
def residueAux : List ℕ → ℕ
  | [] => 0        -- Empty sequence, residue is 0.
  | 0 :: s => 1 + s.length -- If the largest degree is 0 (and the list is sorted), all are 0.
  | d :: rest => residueAux (havelHakimiStep (d :: rest)) -- Apply one reduction step and recurse.
termination_by l => l.length
decreasing_by
  simp_wf
  rw [havelHakimiStep_length_cons]

/--
The residue of a graph `G`: the number of zeros remaining after iteratively applying the
Havel-Hakimi algorithm to the degree sequence until all remaining degrees are zero.
Starts with the descending degree sequence and applies the Havel-Hakimi process.
-/
noncomputable def residue [Fintype α] (G : SimpleGraph α) [DecidableRel G.Adj] : ℕ :=
  -- Get the degree sequence sorted in descending order and apply `residueAux`.
  residueAux ((Finset.univ.val.map fun v => G.degree v).sort (· ≥ ·))

/-- The number of triangles (3-cliques) of `G` incident to vertex `v`:
the number of 3-element cliques containing `v`. -/
noncomputable def numTrianglesAtVertex [Fintype α] [DecidableEq α] (G : SimpleGraph α)
    [DecidableRel G.Adj] (v : α) : ℕ :=
  ((G.cliqueFinset 3).filter (fun s => v ∈ s)).card

end SimpleGraph

namespace WrittenOnTheWallII.GraphConjecture431a

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The set of vertices of degree two. -/
def degreeTwoVertices (G : SimpleGraph V) [DecidableRel G.Adj] : Finset V :=
  Finset.univ.filter fun v => G.degree v = 2

/-- DeLaViña's `N(S)`: the union of open vertex neighborhoods. This may
intersect `S`. -/
def setNeighborhood (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Finset V :=
  Finset.univ.filter fun v => ∃ u ∈ S, G.Adj u v

/-- DeLaViña's `peN(S)`: the number of vertices outside `S` that have exactly one
neighbor in `S`. -/
def privateExternalNeighborCount (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) : ℕ :=
  (Finset.univ.filter fun v => v ∉ S ∧ (S.filter (G.Adj v)).card = 1).card

/-- `Tmin(G)`: the minimum of the number of triangles containing `v`, over all
vertices `v`. -/
noncomputable def minTrianglesAtVertex [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ℕ :=
  Finset.univ.inf' Finset.univ_nonempty (numTrianglesAtVertex G)

/-- The number of vertices `v` whose number of triangles is `Tmin(G)`. -/
noncomputable def freqMinTriangles [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ℕ :=
  (Finset.univ.filter fun v => numTrianglesAtVertex G v = minTrianglesAtVertex G).card

/-- The adjacency lists of the graph with graph6 code `I?bnVrwyW`. -/
def nbrs : Fin 10 → List (Fin 10) :=
  ![[4, 5, 6, 7, 8, 9], [5, 6, 7, 8, 9], [5, 6, 7, 8, 9], [7, 8], [0, 5, 6, 7, 8, 9],
    [0, 1, 2, 4], [0, 1, 2, 4], [0, 1, 2, 3, 4, 9], [0, 1, 2, 3, 4, 9], [0, 1, 2, 4, 7, 8]]

/-- The counterexample: the graph `I?bnVrwyW` on ten vertices. -/
def G431 : SimpleGraph (Fin 10) where
  Adj u v := v ∈ nbrs u
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel G431.Adj := fun u v => inferInstanceAs (Decidable (v ∈ nbrs u))

/-- Every vertex is reachable from vertex `0`, so the graph is connected. -/
theorem G431_connected : G431.Connected := by
  refine (connected_iff_exists_forall_reachable G431).2 ⟨0, fun v => ?_⟩
  have h05 : G431.Reachable 0 5 := Adj.reachable (by decide)
  have h07 : G431.Reachable 0 7 := Adj.reachable (by decide)
  fin_cases v
  · rfl
  · exact h05.trans (Adj.reachable (by decide))
  · exact h05.trans (Adj.reachable (by decide))
  · exact h07.trans (Adj.reachable (by decide))
  all_goals exact Adj.reachable (by decide)

/- ### The right-hand side: residue, `peN(N(D))` and `|Tmin(G)|` -/

/-- One Havel-Hakimi step, with `List.mergeSort` replaced by `List.insertionSort`. -/
def hhStep : List ℕ → List ℕ
  | [] => []
  | d :: rest => ((rest.take d).map (· - 1) ++ rest.drop d).insertionSort (· ≥ ·)

/-- `havelHakimiStep` agrees with `hhStep`. Insertion sort is structurally recursive, so
`hhStep` evaluates by `rfl` on concrete lists. -/
theorem havelHakimiStep_eq_hhStep (l : List ℕ) : havelHakimiStep l = hhStep l := by
  cases l with
  | nil => rfl
  | cons d rest =>
    simp only [havelHakimiStep, hhStep, List.splitAt_eq]
    exact List.mergeSort_eq_insertionSort (fun a b : ℕ => a ≥ b) _

/-- One step of `residueAux` on a list whose first entry is positive. -/
theorem residueAux_cons_succ (d : ℕ) (rest : List ℕ) :
    residueAux ((d + 1) :: rest) = residueAux (hhStep ((d + 1) :: rest)) := by
  rw [← havelHakimiStep_eq_hhStep, residueAux.eq_3]
  intro h
  omega

/-- One step of `residueAux` on a list `l` whose first entry is positive, with the next list
`l'` computed by `hhStep`. -/
theorem residueAux_step (l l' : List ℕ) (d : ℕ) (rest : List ℕ) (hl : l = (d + 1) :: rest)
    (h : hhStep l = l') : residueAux l = residueAux l' := by
  subst hl
  rw [residueAux_cons_succ, h]

/-- The residue is two. The Havel-Hakimi process runs through
`[6,6,6,6,6,5,5,4,4,2]`, `[5,5,5,5,4,4,4,4,2]`, `[4,4,4,4,4,3,3,2]`, `[3,3,3,3,3,3,2]`,
`[3,3,2,2,2,2]`, `[2,2,2,1,1]`, `[1,1,1,1]`, `[1,1,0]` and `[0,0]`. -/
theorem G431_residue : residue G431 = 2 := by
  have hdeg : (Finset.univ.val.map fun v => G431.degree v) =
      ↑[6, 6, 6, 6, 6, 5, 5, 4, 4, 2] := by
    decide
  have hsort : (Finset.univ.val.map fun v => G431.degree v).sort (· ≥ ·) =
      [6, 6, 6, 6, 6, 5, 5, 4, 4, 2] := by
    rw [hdeg, Multiset.coe_sort, List.mergeSort_eq_self]
    decide
  rw [residue, hsort]
  rw [residueAux_step [6, 6, 6, 6, 6, 5, 5, 4, 4, 2] [5, 5, 5, 5, 4, 4, 4, 4, 2] 5 _ rfl (by simp [hhStep])]
  rw [residueAux_step [5, 5, 5, 5, 4, 4, 4, 4, 2] [4, 4, 4, 4, 4, 3, 3, 2] 4 _ rfl (by simp [hhStep])]
  rw [residueAux_step [4, 4, 4, 4, 4, 3, 3, 2] [3, 3, 3, 3, 3, 3, 2] 3 _ rfl (by simp [hhStep])]
  rw [residueAux_step [3, 3, 3, 3, 3, 3, 2] [3, 3, 2, 2, 2, 2] 2 _ rfl (by simp [hhStep])]
  rw [residueAux_step [3, 3, 2, 2, 2, 2] [2, 2, 2, 1, 1] 2 _ rfl (by simp [hhStep])]
  rw [residueAux_step [2, 2, 2, 1, 1] [1, 1, 1, 1] 1 _ rfl (by simp [hhStep])]
  rw [residueAux_step [1, 1, 1, 1] [1, 1, 0] 0 _ rfl (by simp [hhStep])]
  rw [residueAux_step [1, 1, 0] [0, 0] 0 _ rfl (by simp [hhStep])]
  rw [residueAux.eq_2]
  rfl

/-- Vertex `3` is the only vertex of degree two, its neighbors are `7` and `8`, and no
vertex outside `{7, 8}` has exactly one neighbor in `{7, 8}`. -/
theorem G431_peN :
    privateExternalNeighborCount G431 (setNeighborhood G431 (degreeTwoVertices G431)) = 0 := by
  decide

/-- The thirteen triangles of the counterexample. -/
theorem G431_cliqueFinset : G431.cliqueFinset 3 =
    {{0, 4, 5}, {0, 4, 6}, {0, 4, 7}, {0, 4, 8}, {0, 4, 9}, {0, 7, 9}, {0, 8, 9},
      {1, 7, 9}, {1, 8, 9}, {2, 7, 9}, {2, 8, 9}, {4, 7, 9}, {4, 8, 9}} := by
  decide +kernel

/-- The number of triangles containing each vertex. -/
theorem G431_numTriangles :
    numTrianglesAtVertex G431 = ![7, 2, 2, 0, 7, 1, 1, 5, 5, 9] := by
  funext v
  unfold numTrianglesAtVertex
  rw [G431_cliqueFinset]
  revert v
  decide

/-- The smallest number of triangles containing a vertex is zero. -/
theorem G431_minTriangles : minTrianglesAtVertex G431 = 0 := by
  unfold minTrianglesAtVertex
  rw [G431_numTriangles]
  decide

/-- Vertex `3` is the only vertex in no triangle. -/
theorem G431_freqMinTriangles : freqMinTriangles G431 = 1 := by
  unfold freqMinTriangles
  rw [G431_minTriangles, G431_numTriangles]
  decide

/- ### The left-hand side: the independent domination number is four -/

/-- Every independent set with at most three vertices misses a vertex together with
all of its neighbors. -/
theorem G431_no_small_indep_dom : ∀ D : Finset (Fin 10), D.card ≤ 3 → G431.IsIndepSet D →
    ∃ v, v ∉ D ∧ ∀ w ∈ D, ¬ G431.Adj v w := by
  decide +kernel

/-- The independent domination number is four. The set `{0, 1, 2, 3}` is independent
and dominating, and by `G431_no_small_indep_dom` no smaller set is both. -/
theorem G431_indepDominationNumber : G431.indepDominationNumber = 4 := by
  have hwit : G431.IsNIndepDominatingSet 4 {0, 1, 2, 3} := by
    refine ⟨by decide, fun v => ?_, rfl⟩
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, exists_eq_or_imp, exists_eq_left]
    revert v
    decide
  have hne : {n | ∃ D : Finset (Fin 10), G431.IsNIndepDominatingSet n D}.Nonempty :=
    ⟨4, _, hwit⟩
  unfold indepDominationNumber
  refine le_antisymm (Nat.sInf_le ⟨_, hwit⟩) ?_
  obtain ⟨D, hD⟩ := Nat.sInf_mem hne
  rw [← hD.card_eq]
  by_contra hlt
  obtain ⟨v, hv, hvD⟩ := G431_no_small_indep_dom D (by omega) hD.isIndep
  rcases hD.isDominating v with h | ⟨w, hw, hvw⟩
  · exact hv h
  · exact hvD w hw hvw

/- ### The disproof -/

/-- WOWII Conjecture 431a is false: the graph `I?bnVrwyW` gives `4 ≤ 2 + 0 + 1`. -/
theorem conjecture431a :
    ¬ ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected → 3 < Fintype.card V →
        G.indepDominationNumber ≤
          residue G + privateExternalNeighborCount G (setNeighborhood G (degreeTwoVertices G)) +
            freqMinTriangles G := by
  intro h
  have h431 := h (Fin 10) G431 G431_connected (by simp)
  rw [G431_indepDominationNumber, G431_residue, G431_peN, G431_freqMinTriangles] at h431
  omega

/-- The value reading of `|Tmin(G)|` is also false: the same graph gives `4 ≤ 2 + 0 + 0`. -/
theorem conjecture431a.variants.min_value :
    ¬ ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected → 3 < Fintype.card V →
        G.indepDominationNumber ≤
          residue G + privateExternalNeighborCount G (setNeighborhood G (degreeTwoVertices G)) +
            minTrianglesAtVertex G := by
  intro h
  have h431 := h (Fin 10) G431 G431_connected (by simp)
  rw [G431_indepDominationNumber, G431_residue, G431_peN, G431_minTriangles] at h431
  omega

end WrittenOnTheWallII.GraphConjecture431a
