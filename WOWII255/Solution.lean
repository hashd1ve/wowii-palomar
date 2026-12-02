module

public import Mathlib

@[expose] public section

/-!
# A corrected form of Written on the Wall II, Conjecture 255: proof

WOWII Conjecture 255 of Graffiti.pc (E. DeLaViña, *Written on the Wall II*), announced on
23 February 2007, states: "If G is a simple connected graph, then
γ_t(G) ≥ 2*|C|/[maximum of {N(e): e an edge of G}], where C is the set of vertices that are
centers of G." It is false; the least order of a counterexample is eleven.

This file proves the corrected bound $|C| \le (\gamma_t(G) - 1) \cdot \max_e |N(e)|$ for every
connected graph $G$ on at least two vertices. For graphs with $\gamma_t(G) = t$ it is the
conjectured inequality with the constant $2$ replaced by $t/(t-1)$; for $t = 2$ this is the
conjectured constant. The proof uses the covering argument of T. Newton for the sibling
Conjecture 256 together with $|C| \le n$.

The definitions in namespace `SimpleGraph` are copied from Formal Conjectures (Apache-2.0),
`FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Domination.lean`, at commit
`9870f42b191eef34b172f7f9da2e9c5ac23e771a`. The definition and theorem in namespace
`WrittenOnTheWallII.GraphConjecture255` have the same names and statements as in
`FormalConjectures/WrittenOnTheWallII/GraphConjecture255.lean` of
google-deepmind/formal-conjectures pull request 8344. `SimpleGraph.center` is Mathlib's: the
vertices of minimum eccentricity.

The definitions and the statement are repeated verbatim from `WOWII255/Challenge.lean`.
-/

namespace SimpleGraph

variable {α : Type*} {G : SimpleGraph α}

/-- A set `D` is a total dominating set if every vertex is adjacent to a vertex
in `D`. -/
def IsTotalDominating (G : SimpleGraph α) (D : Set α) : Prop :=
  ∀ v, ∃ w ∈ D, G.Adj v w

/-- An `n`-total dominating set is a total dominating set with `n` vertices. -/
@[mk_iff]
structure IsTotalNDominatingSet (n : ℕ) (D : Finset α) : Prop where
  isTotalDominating : G.IsTotalDominating D
  card_eq : D.card = n

/-- The total domination number of `G`. -/
noncomputable def totalDominationNumber (G : SimpleGraph α) : ℕ :=
  sInf {n | ∃ D : Finset α, G.IsTotalNDominatingSet n D}

end SimpleGraph

namespace WrittenOnTheWallII.GraphConjecture255

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The maximum of $|N(e)|$ over the edges $e = uv$ of $G$, where $N(e) = N(u) \cup N(v)$ is the
union of the open neighborhoods of the two ends (WOWII definition 28). Since $u$ and $v$ are
adjacent, both belong to $N(e)$, so closed neighborhoods give the same set. The value is `0`
for a graph without edges. -/
def maxEdgeNeighborhood (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  (Finset.univ.filter fun p : V × V => G.Adj p.1 p.2).sup
    fun p => (G.neighborFinset p.1 ∪ G.neighborFinset p.2).card

/-- `|C| ≤ (γ_t - 1) · max |N(e)|`. A minimum total dominating set `D` is covered by `|D| - 1`
edges: one edge `w₀ w₁` inside `D`, plus one edge `w p(w)` inside `D` for each other `w ∈ D`.
Every vertex `v` lies in `N(p(v))`, where `p(v) ∈ D` is a neighbor of `v`. This is the covering
argument of T. Newton for Conjecture 256. -/
theorem fixedTotalDomination {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) :
    G.center.ncard ≤ (G.totalDominationNumber - 1) * maxEdgeNeighborhood G := by
  have hne : {n | ∃ D : Finset V, G.IsTotalNDominatingSet n D}.Nonempty := by
    refine ⟨Fintype.card V, Finset.univ, ⟨fun v => ?_, Finset.card_univ⟩⟩
    obtain ⟨w, hw⟩ := hG.preconnected.exists_adj_of_nontrivial v
    exact ⟨w, by simp, hw⟩
  obtain ⟨D, hD⟩ := Nat.sInf_mem hne
  have ht : G.totalDominationNumber = D.card := hD.card_eq.symm
  have hTD := hD.isTotalDominating
  have hM : ∀ u v, G.Adj u v →
      (G.neighborFinset u ∪ G.neighborFinset v).card ≤ maxEdgeNeighborhood G := by
    intro u v h
    have hmem : (u, v) ∈ Finset.univ.filter (fun q : V × V => G.Adj q.1 q.2) := by simpa using h
    exact Finset.le_sup (f := fun q : V × V => (G.neighborFinset q.1 ∪ G.neighborFinset q.2).card)
      hmem
  choose p hpD hpadj using hTD
  obtain ⟨v₀⟩ := hG.nonempty
  have hw₀ : p v₀ ∈ D := hpD v₀
  have hw₁ : p (p v₀) ∈ D := hpD (p v₀)
  have hadj : G.Adj (p v₀) (p (p v₀)) := hpadj (p v₀)
  have hne01 : p v₀ ≠ p (p v₀) := G.ne_of_adj hadj
  set w₀ := p v₀
  set w₁ := p w₀
  set R := (D.erase w₀).erase w₁
  have hcover : (Finset.univ : Finset V) ⊆
      (G.neighborFinset w₀ ∪ G.neighborFinset w₁) ∪
        R.biUnion (fun w => G.neighborFinset w ∪ G.neighborFinset (p w)) := by
    intro v _
    have hv : v ∈ G.neighborFinset (p v) := (G.mem_neighborFinset _ _).mpr (hpadj v).symm
    by_cases h0 : p v = w₀
    · rw [h0] at hv; exact Finset.mem_union_left _ (Finset.mem_union_left _ hv)
    by_cases h1 : p v = w₁
    · rw [h1] at hv; exact Finset.mem_union_left _ (Finset.mem_union_right _ hv)
    refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p v, ?_, Finset.mem_union_left _ hv⟩)
    exact Finset.mem_erase.mpr ⟨h1, Finset.mem_erase.mpr ⟨h0, hpD v⟩⟩
  have hRcard : R.card + 2 = D.card := by
    have h1 : w₁ ∈ D.erase w₀ := Finset.mem_erase.mpr ⟨hne01.symm, hw₁⟩
    have h2 : R.card + 1 = (D.erase w₀).card := Finset.card_erase_add_one h1
    have h3 : (D.erase w₀).card + 1 = D.card := Finset.card_erase_add_one hw₀
    omega
  have hcardV : Fintype.card V ≤ (R.card + 1) * maxEdgeNeighborhood G := by
    calc Fintype.card V = (Finset.univ : Finset V).card := Finset.card_univ.symm
      _ ≤ _ := Finset.card_le_card hcover
      _ ≤ (G.neighborFinset w₀ ∪ G.neighborFinset w₁).card +
            (R.biUnion (fun w => G.neighborFinset w ∪ G.neighborFinset (p w))).card :=
          Finset.card_union_le _ _
      _ ≤ maxEdgeNeighborhood G +
            ∑ w ∈ R, (G.neighborFinset w ∪ G.neighborFinset (p w)).card :=
          Nat.add_le_add (hM _ _ hadj) Finset.card_biUnion_le
      _ ≤ maxEdgeNeighborhood G + ∑ _w ∈ R, maxEdgeNeighborhood G :=
          Nat.add_le_add_left (Finset.sum_le_sum fun w _ => hM _ _ (hpadj w)) _
      _ = (R.card + 1) * maxEdgeNeighborhood G := by
          rw [Finset.sum_const, smul_eq_mul]; ring
  have hC : G.center.ncard ≤ Fintype.card V := by
    calc G.center.ncard ≤ (Set.univ : Set V).ncard := Set.ncard_le_ncard (Set.subset_univ _)
      _ = Fintype.card V := by rw [Set.ncard_univ, Nat.card_eq_fintype_card]
  rw [ht]
  calc G.center.ncard ≤ (R.card + 1) * maxEdgeNeighborhood G := hC.trans hcardV
    _ = (D.card - 1) * maxEdgeNeighborhood G := by congr 1; omega

/--
A corrected form of WOWII Conjecture 255: every connected graph $G$ on at least two vertices
satisfies $|C| \le (\gamma_t(G) - 1) \cdot \max_e |N(e)|$, where $C$ is the set of centers.
Such a graph has $\gamma_t(G) \ge 2$, so the subtraction in `ℕ` is exact. For graphs with
$\gamma_t(G) = t$ this is the conjectured inequality with the constant $2$ replaced by
$t/(t-1)$.
-/
theorem conjecture255.variants.fixed_total_domination [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) :
    G.center.ncard ≤ (G.totalDominationNumber - 1) * maxEdgeNeighborhood G := by
  exact fixedTotalDomination G hG

end WrittenOnTheWallII.GraphConjecture255
