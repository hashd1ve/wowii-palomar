module

public import Mathlib

@[expose] public section

/-!
# Written on the Wall II, Conjecture 431a is false

WOWII Conjecture 431a of Graffiti.pc (E. DeLaViña, *Written on the Wall II*), announced on
8 December 2010, states: "Let G be a connected graph on n > 3 vertices and D the set of
vertices of degree two of G. Then i(G) ≤ residue(G) + peN(N(D)) + |Tmin(G)|."

This file states that the conjecture is false, under both readings of $|T_{\min}(G)|$
(see the two theorems). Both statements are proved in `WOWII431a/Solution.lean` with the
graph `I?bnVrwyW` (graph6) on ten vertices.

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

/--
WOWII Conjecture 431a
states that every connected graph $G$ on $n > 3$ vertices satisfies
$i(G) \le \mathrm{residue}(G) + \mathrm{peN}(N(D)) + |T_{\min}(G)|$,
where $D$ is the set of vertices of degree two of $G$.

Here $i(G)$ is the independent domination number and $\mathrm{residue}(G)$ is the
Havel-Hakimi residue. $N(S)$ is the set of vertices adjacent to at least one vertex of
$S$, and $\mathrm{peN}(S)$ is the number of vertices outside $S$ with exactly one neighbor
in $S$. $T(v)$ is the number of triangles that contain $v$, and $T_{\min}(G)$ is the
smallest value of $T(v)$.

The source defines $T_{\min}$ as a number. We read $|T_{\min}(G)|$ as the number of
vertices $v$ with $T(v) = T_{\min}(G)$ (the frequency reading). The variant
`conjecture431a.variants.min_value` uses the value $T_{\min}(G)$ itself.

The conjecture is false. The graph `I?bnVrwyW` gives $4 \le 2 + 0 + 1$. Under this reading it
is the unique smallest counterexample up to isomorphism.
-/
theorem conjecture431a :
    ¬ ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected → 3 < Fintype.card V →
        G.indepDominationNumber ≤
          residue G + privateExternalNeighborCount G (setNeighborhood G (degreeTwoVertices G)) +
            freqMinTriangles G := by
  sorry

/--
WOWII Conjecture 431a with $|T_{\min}(G)|$ read as the value $T_{\min}(G)$, the smallest
number of triangles that contain a vertex:
$i(G) \le \mathrm{residue}(G) + \mathrm{peN}(N(D)) + T_{\min}(G)$.

This reading already fails on six vertices. Attach a pendant vertex to a vertex of the
part of size three of $K_{2,3}$. The result has $i(G) = 3$, but the bound is $2 + 0 + 0$.
The graph `I?bnVrwyW` also refutes this reading, with $4 \le 2 + 0 + 0$.
-/
theorem conjecture431a.variants.min_value :
    ¬ ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected → 3 < Fintype.card V →
        G.indepDominationNumber ≤
          residue G + privateExternalNeighborCount G (setNeighborhood G (degreeTwoVertices G)) +
            minTrianglesAtVertex G := by
  sorry

end WrittenOnTheWallII.GraphConjecture431a
