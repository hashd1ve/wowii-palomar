module

public import Mathlib

@[expose] public section

/-!
# Written on the Wall II, Conjectures 421b and 421c: proofs

This file proves the four statements of `WOWII421bc/Challenge.lean`. The definitions and
statements are repeated verbatim from that file.

The source statements, announced on 8 December 2010, are:

* **421b.** Let G be a connected graph on n > 3 vertices and M_λ the vertices of maximum
  local independence. Then i(G) ≤ γ(G)*FLOOR[0.5|N_max(e)| - 1].
* **421c.** Let G be a connected graph on n > 3 vertices and M_λ the vertices of maximum
  local independence. Then i(G) ≤ γ(G)(|N[M_λ]| - 3).

Here $i(G)$ is the independent domination number and $\gamma(G)$ the domination number.
For an edge $e = uv$, $N(e)$ is the set of vertices adjacent to $u$ or to $v$ (WOWII
definition 28); it contains $u$ and $v$, and $|N_{\max}(e)|$ is the maximum of $|N(e)|$ over
the edges. The local independence of $v$ is $\lambda(v) = \alpha(G[N(v)])$ (WOWII
definition 4), $\lambda = \max_v \lambda(v)$ and $M_\lambda = \{v : \lambda(v) = \lambda\}$.
For a set $X$ of vertices, $N[X] = X \cup N(X)$ is its closed neighbourhood (WOWII
definition 54).

The definitions in namespace `SimpleGraph` are copied from Formal Conjectures (Apache-2.0),
`FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Domination.lean` and
`Independence.lean`, at commit `9870f42b191eef34b172f7f9da2e9c5ac23e771a`; only docstrings
were added. The definitions and theorems in the namespaces
`WrittenOnTheWallII.GraphConjecture421b` and `WrittenOnTheWallII.GraphConjecture421c` have the
same names and statements as in
`FormalConjectures/WrittenOnTheWallII/GraphConjecture421b.lean` and `GraphConjecture421c.lean`
of google-deepmind/formal-conjectures pull request 8680.
-/

namespace SimpleGraph

variable {α : Type*} {G : SimpleGraph α}

/-- A set `D` is a dominating set for `G` if every vertex of `G` is either in
`D` or adjacent to a vertex of `D`. -/
def IsDominating (G : SimpleGraph α) (D : Set α) : Prop :=
  ∀ v, v ∈ D ∨ ∃ w ∈ D, G.Adj v w

/-- An `n`-dominating set is a dominating set with `n` vertices. -/
@[mk_iff]
structure IsNDominatingSet (n : ℕ) (D : Finset α) : Prop where
  isDominating : G.IsDominating D
  card_eq : D.card = n

/-- The domination number of a graph `G` is the minimum size of a dominating
set. It is `0` if there are no vertices. -/
noncomputable def dominationNumber (G : SimpleGraph α) : ℕ :=
  sInf {n | ∃ D : Finset α, G.IsNDominatingSet n D}

/-- An `n`-independent dominating set is an independent set with `n` vertices that is also a
dominating set. -/
@[mk_iff]
structure IsNIndepDominatingSet (n : ℕ) (D : Finset α) : Prop where
  isIndep : G.IsIndepSet D
  isDominating : G.IsDominating D
  card_eq : D.card = n

/-- The independent domination number `i(G)`: the minimum size of an independent dominating
set. Every maximal independent set is dominating, so the set of sizes is nonempty for a
finite graph. -/
noncomputable def indepDominationNumber (G : SimpleGraph α) : ℕ :=
  sInf {n | ∃ D : Finset α, G.IsNIndepDominatingSet n D}

/-- The local independence `λ(v)`: the independence number of the subgraph induced by the
open neighbourhood of `v`. -/
noncomputable def indepNeighborsCard (G : SimpleGraph α) (v : α) : ℕ :=
  (G.induce (G.neighborSet v)).indepNum

/-! The following three lemmas are copied from Formal Conjectures
(`FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Domination.lean` and
`InducedTreeNeighborhood.lean`), with their instance arguments made explicit. -/

/-- `Finset.univ` is a dominating set, so `dominationNumber` is attained by some dominating
set. -/
lemma exists_isNDominatingSet_dominationNumber [Fintype α]
    (G : SimpleGraph α) :
    ∃ D : Finset α, G.IsNDominatingSet G.dominationNumber D := by
  have hne : {n | ∃ D : Finset α, G.IsNDominatingSet n D}.Nonempty :=
    ⟨_, Finset.univ, ⟨fun v => Or.inl (Finset.mem_univ v), rfl⟩⟩
  exact Nat.sInf_mem hne

/-- Extract an explicit independent neighbour set witnessing `indepNeighborsCard`. -/
lemma exists_indepSet_finset_neighbors [Fintype α] (G : SimpleGraph α) (v : α) :
    ∃ S : Finset α, (∀ s ∈ S, G.Adj v s) ∧ G.IsIndepSet (S : Set α) ∧
      S.card = indepNeighborsCard G v := by
  classical
  obtain ⟨s, hs⟩ := (G.induce (G.neighborSet v)).exists_isNIndepSet_indepNum
  refine ⟨s.image Subtype.val, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
    exact y.property
  · intro x hx y hy hxy
    obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    exact hs.1 hx' hy' (fun h => hxy (congrArg Subtype.val h))
  · rw [Finset.card_image_of_injective _ Subtype.val_injective]
    exact hs.2

/-- The independence number of a neighbourhood is at most the degree. -/
lemma indepNeighborsCard_le_degree [Fintype α] (G : SimpleGraph α) [DecidableRel G.Adj]
    (v : α) : indepNeighborsCard G v ≤ G.degree v := by
  classical
  obtain ⟨s, hs⟩ := (G.induce (G.neighborSet v)).exists_isNIndepSet_indepNum
  calc indepNeighborsCard G v = s.card := hs.2.symm
    _ ≤ Fintype.card (G.neighborSet v) := Finset.card_le_univ s
    _ = G.degree v := by
        rw [← G.card_neighborSet_eq_degree]

end SimpleGraph

namespace WrittenOnTheWallII.GraphConjecture421b

open Finset SimpleGraph

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- `ε(G)`: the maximum over edges `uv` of `|N(u) ∪ N(v)|` (this set contains `u` and `v`),
and `0` if there are no edges. -/
def edgeNbhdMax : ℕ :=
  ((univ ×ˢ univ).filter (fun p : V × V => G.Adj p.1 p.2)).sup
    (fun p => (G.neighborFinset p.1 ∪ G.neighborFinset p.2).card)

end WrittenOnTheWallII.GraphConjecture421b

namespace WrittenOnTheWallII.GraphConjecture421c

open Finset SimpleGraph

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- `λ(G) = max_v λ(v)`, where `λ(v) = α(G[N(v)])`. -/
noncomputable def lambdaMax : ℕ := univ.sup (fun v => G.indepNeighborsCard v)

/-- `M_λ`: the vertices `v` with `λ(v) = λ(G)`. -/
noncomputable def Mlambda : Finset V :=
  univ.filter (fun v => G.indepNeighborsCard v = lambdaMax G)

/-- The closed neighbourhood `N[S] = S ∪ N(S)` of a set of vertices. -/
def closedNbhd (S : Finset V) : Finset V :=
  S ∪ univ.filter (fun v => ∃ u ∈ S, G.Adj u v)

end WrittenOnTheWallII.GraphConjecture421c

open Finset SimpleGraph

set_option linter.unusedSectionVars false

namespace WrittenOnTheWallII.GraphConjecture421bc

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

open WrittenOnTheWallII.GraphConjecture421b WrittenOnTheWallII.GraphConjecture421c

/- ## Elementary lemmas -/

lemma indep_insert' {X : Finset V} {a : V} (hX : G.IsIndepSet (X : Set V))
    (ha : ∀ x ∈ X, ¬ G.Adj a x) : G.IsIndepSet ((insert a X : Finset V) : Set V) := by
  intro x hx y hy hxy
  rw [mem_coe, mem_insert] at hx hy
  rcases hx with rfl | hx <;> rcases hy with rfl | hy
  · exact absurd rfl hxy
  · exact ha y hy
  · exact fun h => ha x hx h.symm
  · exact hX hx hy hxy

lemma indep_singleton' (b : V) : G.IsIndepSet (({b} : Finset V) : Set V) := by
  intro x hx y hy hxy
  rw [mem_coe, mem_singleton] at hx hy
  exact absurd (hx.trans hy.symm) hxy

lemma indepDom_le_card (D : Finset V) (hind : G.IsIndepSet (D : Set V))
    (hdom : G.IsDominating (D : Set V)) : G.indepDominationNumber ≤ D.card :=
  Nat.sInf_le ⟨D, ⟨hind, hdom, rfl⟩⟩

lemma walk_mem_of_adj_closed (C : Finset V) (hC : ∀ y ∈ C, ∀ x, G.Adj y x → x ∈ C) :
    ∀ {a b : V} (_ : G.Walk a b), a ∈ C → b ∈ C := by
  intro a b p
  induction p with
  | nil => exact id
  | cons h _ ih => exact fun ha => ih (hC _ ha _ h)

/-- In a connected graph, a nonempty vertex set closed under adjacency is everything. -/
lemma eq_univ_of_adj_closed (hG : G.Connected) (C : Finset V) (v : V) (hv : v ∈ C)
    (hC : ∀ y ∈ C, ∀ x, G.Adj y x → x ∈ C) : C = univ := by
  apply eq_univ_of_forall
  intro u
  obtain ⟨p⟩ := hG.preconnected v u
  exact walk_mem_of_adj_closed G C hC p hv

lemma exists_neighbor (hG : G.Connected) (hcard : 1 < Fintype.card V) (v : V) :
    ∃ w, G.Adj v w := by
  by_contra h
  push Not at h
  have huniv := eq_univ_of_adj_closed G hG {v} v (mem_singleton_self v) (by
    intro y hy x hyx
    rw [mem_singleton] at hy
    subst hy
    exact absurd hyx (h x))
  have hc := congrArg Finset.card huniv
  rw [card_singleton, card_univ] at hc
  omega

lemma exists_max_indep_subset (U : Finset V) : ∃ J ⊆ U, G.IsIndepSet (J : Set V) ∧
    ∀ X ⊆ U, G.IsIndepSet (X : Set V) → X.card ≤ J.card := by
  classical
  obtain ⟨J, hJF, hJmax⟩ := (U.powerset.filter (fun X : Finset V => G.IsIndepSet (X : Set V))).exists_max_image
    Finset.card ⟨∅, by
      rw [mem_filter, mem_powerset]
      refine ⟨empty_subset _, ?_⟩
      intro a ha
      simp at ha⟩
  rw [mem_filter, mem_powerset] at hJF
  refine ⟨J, hJF.1, hJF.2, fun X hXU hX => hJmax X ?_⟩
  rw [mem_filter, mem_powerset]
  exact ⟨hXU, hX⟩

/- ## The Bollobás–Cockayne lemma -/

/-- **Bollobás–Cockayne lemma.** Let `S` be a dominating set and `I ⊆ S` independent, such that
every `s ∈ S \ I` has a neighbour `t ∈ I` for which every independent subset of
`N(s) \ N[t]` has at most `c s` elements. Then `i(G) ≤ |I| + ∑_{s ∈ S \ I} c s`. -/
theorem bollobas_cockayne (S I : Finset V) (hS : G.IsDominating (S : Set V)) (_hIS : I ⊆ S)
    (hI : G.IsIndepSet (I : Set V)) (c : V → ℕ)
    (ht : ∀ s ∈ S \ I, ∃ t ∈ I, G.Adj s t ∧
      ∀ X : Finset V, G.IsIndepSet (X : Set V) →
        (∀ x ∈ X, G.Adj s x ∧ x ≠ t ∧ ¬ G.Adj t x) → X.card ≤ c s) :
    G.indepDominationNumber ≤ I.card + ∑ s ∈ S \ I, c s := by
  classical
  -- `U` is the set of vertices outside `N[I]`
  obtain ⟨U, hU⟩ : ∃ U : Finset V, ∀ u, u ∈ U ↔ (u ∉ I ∧ ∀ i ∈ I, ¬ G.Adj u i) :=
    ⟨univ.filter (fun u => u ∉ I ∧ ∀ i ∈ I, ¬ G.Adj u i), fun u => by simp⟩
  -- `J` is a maximum independent subset of `U`
  obtain ⟨J, hJU, hJind, hJmax⟩ := exists_max_indep_subset G U
  have hJdom : ∀ u ∈ U, u ∈ J ∨ ∃ j ∈ J, G.Adj u j := by
    intro u hu
    by_contra hcon
    push Not at hcon
    obtain ⟨huJ, hadj⟩ := hcon
    have := hJmax (insert u J) (insert_subset hu hJU) (indep_insert' G hJind hadj)
    rw [card_insert_of_notMem huJ] at this
    omega
  have hSN : ∀ s ∈ S, s ∈ I ∨ ∃ i ∈ I, G.Adj s i := by
    intro s hs
    by_cases hsI : s ∈ I
    · exact Or.inl hsI
    · obtain ⟨t, htI, hst, -⟩ := ht s (mem_sdiff.2 ⟨hs, hsI⟩)
      exact Or.inr ⟨t, htI, hst⟩
  -- `I ∪ J` is independent and dominating
  have hDind : G.IsIndepSet ((I ∪ J : Finset V) : Set V) := by
    intro x hx y hy hxy
    rw [mem_coe, mem_union] at hx hy
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact hI hx hy hxy
    · exact fun h => ((hU y).1 (hJU hy)).2 x hx h.symm
    · exact ((hU x).1 (hJU hx)).2 y hy
    · exact hJind hx hy hxy
  have hDdom : G.IsDominating ((I ∪ J : Finset V) : Set V) := by
    intro v
    simp only [mem_coe, mem_union]
    by_cases hv : v ∈ U
    · rcases hJdom v hv with h | ⟨j, hj, hvj⟩
      · exact Or.inl (Or.inr h)
      · exact Or.inr ⟨j, Or.inr hj, hvj⟩
    · rw [hU] at hv
      push Not at hv
      by_cases hvI : v ∈ I
      · exact Or.inl (Or.inl hvI)
      · obtain ⟨i, hi, hvi⟩ := hv hvI
        exact Or.inr ⟨i, Or.inl hi, hvi⟩
  -- every vertex of `J` has a neighbour in `S \ I`
  have hJsub : J ⊆ (S \ I).biUnion (fun s => J.filter (fun x => G.Adj s x)) := by
    intro u hu
    have huU := (hU u).1 (hJU hu)
    have huS : u ∉ S := by
      intro huS
      rcases hSN u huS with h | ⟨i, hi, hui⟩
      · exact huU.1 h
      · exact huU.2 i hi hui
    rw [mem_biUnion]
    rcases hS u with h | ⟨w, hw, huw⟩
    · exact absurd h huS
    · have hwI : w ∉ I := fun hwI => huU.2 w hwI huw
      exact ⟨w, mem_sdiff.2 ⟨hw, hwI⟩, mem_filter.2 ⟨hu, huw.symm⟩⟩
  have hJcard : J.card ≤ ∑ s ∈ S \ I, c s := by
    calc J.card ≤ ((S \ I).biUnion (fun s => J.filter (fun x => G.Adj s x))).card :=
          card_le_card hJsub
      _ ≤ ∑ s ∈ S \ I, (J.filter (fun x => G.Adj s x)).card := card_biUnion_le
      _ ≤ ∑ s ∈ S \ I, c s := by
        apply sum_le_sum
        intro s hs
        obtain ⟨t, htI, -, hX⟩ := ht s hs
        apply hX
        · exact hJind.mono (coe_subset.2 (filter_subset _ _))
        · intro x hx
          rw [mem_filter] at hx
          have hxU := (hU x).1 (hJU hx.1)
          refine ⟨hx.2, ?_, ?_⟩
          · rintro rfl
            exact hxU.1 htI
          · intro htx
            exact hxU.2 t htI htx.symm
  calc G.indepDominationNumber ≤ (I ∪ J).card := indepDom_le_card G _ hDind hDdom
    _ ≤ I.card + J.card := card_union_le _ _
    _ ≤ I.card + ∑ s ∈ S \ I, c s := by omega

/-- The Bollobás–Cockayne lemma with a uniform charge `m`. -/
theorem bollobas_cockayne_uniform (S I : Finset V) (hS : G.IsDominating (S : Set V))
    (hIS : I ⊆ S) (hI : G.IsIndepSet (I : Set V)) (m : ℕ)
    (ht : ∀ s ∈ S \ I, ∃ t ∈ I, G.Adj s t ∧
      ∀ X : Finset V, G.IsIndepSet (X : Set V) →
        (∀ x ∈ X, G.Adj s x ∧ x ≠ t ∧ ¬ G.Adj t x) → X.card ≤ m) :
    G.indepDominationNumber ≤ I.card + (S.card - I.card) * m := by
  have h := bollobas_cockayne G S I hS hIS hI (fun _ => m) ht
  simp only [sum_const, smul_eq_mul, card_sdiff_of_subset hIS] at h
  exact h

/-- Greedy choice: for any weight `f`, every `T` contains an independent `I` such that each
`s ∈ T \ I` has a neighbour `t ∈ I` with `f s ≤ f t`. -/
theorem exists_greedy_indep (f : V → ℕ) (T : Finset V) : ∃ I ⊆ T, G.IsIndepSet (I : Set V) ∧
    ∀ s ∈ T \ I, ∃ t ∈ I, G.Adj s t ∧ f s ≤ f t := by
  induction T using Finset.strongInduction with
  | H T ih =>
    rcases T.eq_empty_or_nonempty with hT | hne
    · subst hT
      refine ⟨∅, empty_subset _, ?_, ?_⟩
      · intro a ha
        simp at ha
      · intro s hs
        simp at hs
    · obtain ⟨s0, hs0, hmax⟩ := T.exists_max_image f hne
      have hT' : T.filter (fun v => v ≠ s0 ∧ ¬ G.Adj s0 v) ⊂ T :=
        filter_ssubset.2 ⟨s0, hs0, by simp⟩
      obtain ⟨I', hI'T, hI'ind, hI'⟩ := ih _ hT'
      refine ⟨insert s0 I', ?_, ?_, ?_⟩
      · exact insert_subset hs0 (hI'T.trans (filter_subset _ _))
      · apply indep_insert' G hI'ind
        intro x hx
        exact (mem_filter.1 (hI'T hx)).2.2
      · intro s hs
        rw [mem_sdiff, mem_insert, not_or] at hs
        obtain ⟨hsT, hss0, hsI'⟩ := hs
        by_cases hadj : G.Adj s0 s
        · exact ⟨s0, mem_insert_self _ _, hadj.symm, hmax s hsT⟩
        · obtain ⟨t, htI', hst, hft⟩ :=
            hI' s (mem_sdiff.2 ⟨mem_filter.2 ⟨hsT, hss0, hadj⟩, hsI'⟩)
          exact ⟨t, mem_insert_of_mem htI', hst, hft⟩

lemma one_le_card_of_cover (S I : Finset V) (hS : G.IsDominating (S : Set V)) (x : V)
    (hI : ∀ s ∈ S \ I, ∃ t ∈ I, G.Adj s t) : 1 ≤ I.card := by
  rw [Nat.one_le_iff_ne_zero, Ne, card_eq_zero]
  intro hI0
  subst hI0
  have hSne : ∃ s, s ∈ S := by
    rcases hS x with h | ⟨w, hw, -⟩
    · exact ⟨x, h⟩
    · exact ⟨w, hw⟩
  obtain ⟨s, hs⟩ := hSne
  obtain ⟨t, ht, -⟩ := hI s (by simpa using hs)
  simp at ht

lemma one_le_dominationNumber (hcard : 3 < Fintype.card V) : 1 ≤ G.dominationNumber := by
  obtain ⟨S, hSdom, hScard⟩ := G.exists_isNDominatingSet_dominationNumber
  obtain ⟨x⟩ : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  rw [← hScard, Nat.one_le_iff_ne_zero, Ne, card_eq_zero]
  rintro rfl
  rcases hSdom x with h | ⟨w, hw, -⟩
  · simp at h
  · simp at hw

/- ## Arithmetic -/

lemma arith_strong (i a g m k : ℕ) (h : i ≤ a + (g - a) * m) (ha : 1 ≤ a) (hag : a ≤ g)
    (hmk : m ≤ k) (hk : 1 ≤ k) : i ≤ 1 + (g - 1) * k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hag
  rw [Nat.add_sub_cancel_left] at h
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le ha
  have e : 1 + b + d - 1 = b + d := by omega
  rw [e]
  have h1 : d * m ≤ d * k := Nat.mul_le_mul le_rfl hmk
  have h2 : b * 1 ≤ b * k := Nat.mul_le_mul le_rfl hk
  nlinarith

lemma strong_to_weak (i g k : ℕ) (h : i ≤ 1 + (g - 1) * k) (hg : 1 ≤ g) (hk : 1 ≤ k) :
    i ≤ g * k := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hg
  rw [Nat.add_sub_cancel_left] at h
  nlinarith

lemma floor_half_sub_one (n : ℕ) (hn : 2 ≤ n) :
    ⌊((n : ℚ) / 2 - 1)⌋ = ((n / 2 - 1 : ℕ) : ℤ) := by
  have h2 : ((n : ℚ) / 2) = ((n : ℕ) : ℚ) / ((2 : ℕ) : ℚ) := by norm_num
  rw [Int.floor_sub_one, h2, Rat.floor_natCast_div_natCast]
  simp only [Nat.cast_ofNat]
  omega

/- ## Conjecture 421b -/

lemma le_edgeNbhdMax {u w : V} (h : G.Adj u w) :
    (G.neighborFinset u ∪ G.neighborFinset w).card ≤ edgeNbhdMax G := by
  have hmem : (u, w) ∈ (univ ×ˢ univ : Finset (V × V)).filter
      (fun p : V × V => G.Adj p.1 p.2) := by
    simp [h]
  exact Finset.le_sup (f := fun p : V × V => (G.neighborFinset p.1 ∪ G.neighborFinset p.2).card)
    hmem

lemma card_four_distinct {a b c d : V} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c)
    (hbd : b ≠ d) (hcd : c ≠ d) : ({a, b, c, d} : Finset V).card = 4 := by
  rw [card_insert_of_notMem (by simp [hab, hac, had]),
    card_insert_of_notMem (by simp [hbc, hbd]), card_pair hcd]

lemma edge_four_helper
    (hle : ∀ u w, G.Adj u w → (G.neighborFinset u ∪ G.neighborFinset w).card ≤ 3)
    {u w y x : V} (huw : G.Adj u w) (huy : G.Adj u y) (hyw : y ≠ w) (hyx : G.Adj y x) :
    x = u ∨ x = w := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hxu, hxw⟩ := hcon
  have hsub : ({u, w, y, x} : Finset V) ⊆ G.neighborFinset u ∪ G.neighborFinset y := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    simp only [mem_union, mem_neighborFinset]
    rcases hz with rfl | rfl | rfl | rfl
    · exact Or.inr huy.symm
    · exact Or.inl huw
    · exact Or.inl huy
    · exact Or.inr hyx
  have h4 : ({u, w, y, x} : Finset V).card = 4 :=
    card_four_distinct huw.ne huy.ne (Ne.symm hxu) (Ne.symm hyw) (Ne.symm hxw) hyx.ne
  have h1 := card_le_card hsub
  have h2 := hle u y huy
  omega

/-- `ε ≥ 4` for a connected graph on at least four vertices. -/
theorem four_le_edgeNbhdMax (hG : G.Connected) (hcard : 3 < Fintype.card V) :
    4 ≤ edgeNbhdMax G := by
  by_contra hlt
  push Not at hlt
  have hle : ∀ u w, G.Adj u w → (G.neighborFinset u ∪ G.neighborFinset w).card ≤ 3 := by
    intro u w h
    have := le_edgeNbhdMax G h
    omega
  obtain ⟨u⟩ : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨w, huw⟩ := exists_neighbor G hG (by omega) u
  have hclosed : ∀ y ∈ G.neighborFinset u ∪ G.neighborFinset w, ∀ x, G.Adj y x →
      x ∈ G.neighborFinset u ∪ G.neighborFinset w := by
    intro y hy x hyx
    simp only [mem_union, mem_neighborFinset] at hy ⊢
    rcases hy with hy | hy
    · by_cases hyw : y = w
      · subst hyw
        exact Or.inr hyx
      · rcases edge_four_helper G hle huw hy hyw hyx with rfl | rfl
        · exact Or.inr huw.symm
        · exact Or.inl huw
    · by_cases hyu : y = u
      · subst hyu
        exact Or.inl hyx
      · rcases edge_four_helper G hle huw.symm hy hyu hyx with rfl | rfl
        · exact Or.inl huw
        · exact Or.inr huw.symm
  have huniv := eq_univ_of_adj_closed G hG _ u (by simp [huw.symm]) hclosed
  have h3 := hle u w huw
  rw [huniv, card_univ] at h3
  omega

/-- The charge for 421b: if `s ~ t` and `deg s ≤ deg t`, then `|N(s) \ N[t]| ≤ ε/2 - 1`. -/
lemma charge_421b {s t : V} (hst : G.Adj s t) (hdeg : G.degree s ≤ G.degree t) (X : Finset V)
    (hX : ∀ x ∈ X, G.Adj s x ∧ x ≠ t ∧ ¬ G.Adj t x) : X.card ≤ edgeNbhdMax G / 2 - 1 := by
  have htX : t ∉ X := fun h => (hX t h).2.1 rfl
  have h1 : insert t X ⊆ G.neighborFinset s := by
    intro z hz
    rcases mem_insert.1 hz with rfl | hz
    · exact (G.mem_neighborFinset _ _).2 hst
    · exact (G.mem_neighborFinset _ _).2 (hX z hz).1
  have c1 := card_le_card h1
  rw [card_insert_of_notMem htX, card_neighborFinset_eq_degree] at c1
  have h2 : insert t (X ∪ G.neighborFinset t) ⊆ G.neighborFinset s ∪ G.neighborFinset t := by
    intro z hz
    rw [mem_insert, mem_union] at hz
    rcases hz with rfl | hz | hz
    · exact mem_union_left _ ((G.mem_neighborFinset _ _).2 hst)
    · exact mem_union_left _ ((G.mem_neighborFinset _ _).2 (hX z hz).1)
    · exact mem_union_right _ hz
  have hdisj : Disjoint X (G.neighborFinset t) := by
    rw [Finset.disjoint_left]
    intro z hz hzt
    exact (hX z hz).2.2 ((G.mem_neighborFinset _ _).1 hzt)
  have htn : t ∉ X ∪ G.neighborFinset t := by
    rw [mem_union, not_or]
    exact ⟨htX, G.notMem_neighborFinset_self t⟩
  have c2 := card_le_card h2
  rw [card_insert_of_notMem htn, card_union_of_disjoint hdisj,
    card_neighborFinset_eq_degree] at c2
  have c3 := le_edgeNbhdMax G hst
  omega

/-- Strong form of 421b: `i ≤ 1 + (γ - 1) · (ε/2 - 1)`. -/
theorem conjecture421b_strong (hG : G.Connected) (hcard : 3 < Fintype.card V) :
    G.indepDominationNumber ≤ 1 + (G.dominationNumber - 1) * (edgeNbhdMax G / 2 - 1) := by
  obtain ⟨S, hSdom, hScard⟩ := G.exists_isNDominatingSet_dominationNumber
  obtain ⟨I, hIS, hIind, hIt⟩ := exists_greedy_indep G (fun v => G.degree v) S
  obtain ⟨x0⟩ : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  have hIne : 1 ≤ I.card := one_le_card_of_cover G S I hSdom x0 (fun s hs => by
    obtain ⟨t, ht, hst, -⟩ := hIt s hs
    exact ⟨t, ht, hst⟩)
  have h4 := four_le_edgeNbhdMax G hG hcard
  have hcore := bollobas_cockayne_uniform G S I hSdom hIS hIind (edgeNbhdMax G / 2 - 1) (by
    intro s hs
    obtain ⟨t, htI, hst, hdeg⟩ := hIt s hs
    exact ⟨t, htI, hst, fun X _ hX => charge_421b G hst hdeg X hX⟩)
  rw [hScard] at hcore
  exact arith_strong _ _ _ _ _ hcore hIne (by rw [← hScard]; exact card_le_card hIS) le_rfl
    (by omega)

/-- **WOWII Conjecture 421b.** -/
theorem conjecture421b (hG : G.Connected) (hcard : 3 < Fintype.card V) :
    (G.indepDominationNumber : ℤ) ≤
      (G.dominationNumber : ℤ) * ⌊((edgeNbhdMax G : ℚ) / 2 - 1)⌋ := by
  have h4 := four_le_edgeNbhdMax G hG hcard
  have hstrong := conjecture421b_strong G hG hcard
  have hγ := one_le_dominationNumber G hcard
  have hweak := strong_to_weak _ _ _ hstrong hγ (by omega)
  rw [floor_half_sub_one (edgeNbhdMax G) (by omega)]
  have h := (Nat.cast_le (α := ℤ)).2 hweak
  rw [Nat.cast_mul] at h
  exact h

/- ## Conjecture 421c -/

lemma mem_Mlambda {w : V} : w ∈ Mlambda G ↔ G.indepNeighborsCard w = lambdaMax G := by
  simp [Mlambda]

lemma mem_closedNbhd {S : Finset V} {v : V} :
    v ∈ closedNbhd G S ↔ v ∈ S ∨ ∃ u ∈ S, G.Adj u v := by
  simp [closedNbhd]

lemma lambda_le_lambdaMax (v : V) : G.indepNeighborsCard v ≤ lambdaMax G :=
  Finset.le_sup (f := fun v => G.indepNeighborsCard v) (mem_univ v)

lemma exists_mem_Mlambda (x : V) : ∃ v, v ∈ Mlambda G := by
  obtain ⟨v, -, hv⟩ := exists_mem_eq_sup (univ : Finset V) ⟨x, mem_univ x⟩
    (fun v => G.indepNeighborsCard v)
  exact ⟨v, (mem_Mlambda G).2 hv.symm⟩

/-- An independent set inside `N(v)` has at most `λ(v)` elements. -/
lemma card_le_lambda_of_indep {v : V} (X : Finset V) (hXadj : ∀ x ∈ X, G.Adj v x)
    (hX : G.IsIndepSet (X : Set V)) : X.card ≤ G.indepNeighborsCard v := by
  classical
  have hind : (G.induce (G.neighborSet v)).IsIndepSet
      ((X.subtype (fun x => x ∈ G.neighborSet v) : Finset (G.neighborSet v)) :
        Set (G.neighborSet v)) := by
    intro a ha b hb hab
    rw [mem_coe, mem_subtype] at ha hb
    exact hX ha hb (fun h => hab (Subtype.ext h))
  have h1 := hind.card_le_indepNum
  have hfilt : X.filter (fun x => x ∈ G.neighborSet v) = X :=
    filter_true_of_mem (fun x hx => hXadj x hx)
  rw [card_subtype, hfilt] at h1
  exact h1

lemma one_le_lambda {v w : V} (h : G.Adj v w) : 1 ≤ G.indepNeighborsCard v := by
  have := card_le_lambda_of_indep G {w}
    (fun x hx => by rw [mem_singleton] at hx; subst hx; exact h) (indep_singleton' G w)
  rwa [card_singleton] at this

/-- The charge for 421c: an independent subset of `N(s) \ N[t]` has at most `λ(s) - 1`
elements. -/
lemma charge_421c {s t : V} (hst : G.Adj s t) (X : Finset V) (hXind : G.IsIndepSet (X : Set V))
    (hX : ∀ x ∈ X, G.Adj s x ∧ x ≠ t ∧ ¬ G.Adj t x) :
    X.card + 1 ≤ G.indepNeighborsCard s := by
  have htX : t ∉ X := fun h => (hX t h).2.1 rfl
  have := card_le_lambda_of_indep G (insert t X) (by
      intro x hx
      rcases mem_insert.1 hx with rfl | hx
      · exact hst
      · exact (hX x hx).1)
    (indep_insert' G hXind (fun x hx => (hX x hx).2.2))
  rwa [card_insert_of_notMem htX] at this

lemma card_insert_nbhd (w : V) : (insert w (G.neighborFinset w)).card = G.degree w + 1 := by
  rw [card_insert_of_notMem (G.notMem_neighborFinset_self w), card_neighborFinset_eq_degree]

lemma insert_nbhd_subset_closedNbhd {S : Finset V} {w : V} (hw : w ∈ S) :
    insert w (G.neighborFinset w) ⊆ closedNbhd G S := by
  intro z hz
  rw [mem_closedNbhd]
  rcases mem_insert.1 hz with h | h
  · subst h
    exact Or.inl hw
  · exact Or.inr ⟨w, hw, (G.mem_neighborFinset w z).1 h⟩

lemma lambdaMax_succ_le_nu {w : V} (hw : w ∈ Mlambda G) :
    lambdaMax G + 1 ≤ (closedNbhd G (Mlambda G)).card := by
  have h1 := card_le_card (insert_nbhd_subset_closedNbhd G hw)
  rw [card_insert_nbhd] at h1
  have h2 := indepNeighborsCard_le_degree G w
  have h3 := (mem_Mlambda G).1 hw
  omega

/-- If `ν ≤ λ + 1`, then `N[w] = N[M_λ]` and `deg w = λ` for every `w ∈ M_λ`. -/
lemma closedNbhd_eq_of_tight (hν : (closedNbhd G (Mlambda G)).card ≤ lambdaMax G + 1)
    {w : V} (hw : w ∈ Mlambda G) :
    insert w (G.neighborFinset w) = closedNbhd G (Mlambda G) ∧ G.degree w = lambdaMax G := by
  have hsub := insert_nbhd_subset_closedNbhd G hw
  have h1 := card_le_card hsub
  rw [card_insert_nbhd] at h1
  have h2 := indepNeighborsCard_le_degree G w
  have hw' := (mem_Mlambda G).1 hw
  refine ⟨eq_of_subset_of_card_le hsub ?_, by omega⟩
  rw [card_insert_nbhd]
  omega

lemma nbhd_indep_of_lambda_eq_degree {w : V} (h : G.indepNeighborsCard w = G.degree w) :
    G.IsIndepSet (G.neighborFinset w : Set V) := by
  obtain ⟨X, hXadj, hXind, hXcard⟩ := exists_indepSet_finset_neighbors G w
  have hsub : X ⊆ G.neighborFinset w := fun x hx => (G.mem_neighborFinset w x).2 (hXadj x hx)
  have heq : X = G.neighborFinset w := eq_of_subset_of_card_le hsub (by
    rw [card_neighborFinset_eq_degree, hXcard, h])
  rw [← heq]
  exact hXind

/-- If `ν ≤ λ + 1` and `λ ≥ 2`, then `M_λ` is independent. -/
lemma Mlambda_indep_of_tight (hν : (closedNbhd G (Mlambda G)).card ≤ lambdaMax G + 1)
    (hL : 2 ≤ lambdaMax G) {v w : V} (hv : v ∈ Mlambda G) (hw : w ∈ Mlambda G) :
    ¬ G.Adj v w := by
  intro hvw
  obtain ⟨hCv, hdv⟩ := closedNbhd_eq_of_tight G hν hv
  obtain ⟨hCw, -⟩ := closedNbhd_eq_of_tight G hν hw
  have hLv := (mem_Mlambda G).1 hv
  have hind := nbhd_indep_of_lambda_eq_degree G
    (show G.indepNeighborsCard v = G.degree v by omega)
  have hcard : 1 < (G.neighborFinset v).card := by
    rw [card_neighborFinset_eq_degree]
    omega
  obtain ⟨x, hx, hxw⟩ := exists_mem_ne hcard w
  have hxC : x ∈ insert w (G.neighborFinset w) := by
    rw [hCw, ← hCv]
    exact mem_insert_of_mem hx
  rcases mem_insert.1 hxC with h | h
  · exact hxw h
  · have hwN : w ∈ G.neighborFinset v := (G.mem_neighborFinset v w).2 hvw
    exact hind hwN hx (Ne.symm hxw) ((G.mem_neighborFinset w x).1 h)

/-- The case `ν ≤ λ + 1`, `λ = 2` is impossible on at least four vertices. -/
lemma tight_lambda_two_false (hG : G.Connected) (hcard : 3 < Fintype.card V)
    (hν : (closedNbhd G (Mlambda G)).card ≤ lambdaMax G + 1) (hL : lambdaMax G = 2) : False := by
  obtain ⟨x0⟩ : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨v0, hv0M⟩ := exists_mem_Mlambda G x0
  obtain ⟨hC, -⟩ := closedNbhd_eq_of_tight G hν hv0M
  have hclosed : ∀ y ∈ insert v0 (G.neighborFinset v0), ∀ x, G.Adj y x →
      x ∈ insert v0 (G.neighborFinset v0) := by
    intro y hy x hyx
    rcases mem_insert.1 hy with h | hy
    · subst h
      exact mem_insert_of_mem ((G.mem_neighborFinset _ _).2 hyx)
    · by_contra hx
      rw [mem_insert, not_or, mem_neighborFinset] at hx
      obtain ⟨hxv, hnadj⟩ := hx
      have hyv : G.Adj y v0 := ((G.mem_neighborFinset _ _).1 hy).symm
      have h2 : ({v0, x} : Finset V).card ≤ G.indepNeighborsCard y := by
        apply card_le_lambda_of_indep G
        · intro z hz
          rw [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact hyv
          · exact hyx
        · apply indep_insert' G (indep_singleton' G x)
          intro z hz
          rw [mem_singleton] at hz
          subst hz
          exact hnadj
      rw [card_pair (Ne.symm hxv)] at h2
      have hyM : y ∈ Mlambda G := by
        rw [mem_Mlambda]
        have := lambda_le_lambdaMax G y
        omega
      obtain ⟨hCy, -⟩ := closedNbhd_eq_of_tight G hν hyM
      have hxy : x ∈ insert y (G.neighborFinset y) :=
        mem_insert_of_mem ((G.mem_neighborFinset _ _).2 hyx)
      rw [hCy, ← hC, mem_insert, mem_neighborFinset] at hxy
      rcases hxy with h | h
      · exact hxv h
      · exact hnadj h
  have huniv := eq_univ_of_adj_closed G hG _ v0 (mem_insert_self _ _) hclosed
  have hc := congrArg Finset.card huniv
  rw [hC, card_univ] at hc
  omega

lemma closedNbhd_univ_of_lambda_le_one (hG : G.Connected) (hcard : 3 < Fintype.card V)
    (hL : lambdaMax G ≤ 1) : closedNbhd G (Mlambda G) = univ := by
  apply eq_univ_of_forall
  intro v
  rw [mem_closedNbhd]
  left
  rw [mem_Mlambda]
  obtain ⟨w, hw⟩ := exists_neighbor G hG (by omega) v
  have h1 := one_le_lambda G hw
  have h2 := lambda_le_lambdaMax G v
  omega

/-- `ν ≥ 4` for a connected graph on at least four vertices. -/
theorem four_le_nu (hG : G.Connected) (hcard : 3 < Fintype.card V) :
    4 ≤ (closedNbhd G (Mlambda G)).card := by
  obtain ⟨x0⟩ : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨v0, hv0⟩ := exists_mem_Mlambda G x0
  have hge := lambdaMax_succ_le_nu G hv0
  by_cases hL1 : lambdaMax G ≤ 1
  · rw [closedNbhd_univ_of_lambda_le_one G hG hcard hL1, card_univ]
    omega
  · by_cases htight : (closedNbhd G (Mlambda G)).card ≤ lambdaMax G + 1
    · by_cases hL2 : lambdaMax G = 2
      · exact (tight_lambda_two_false G hG hcard htight hL2).elim
      · omega
    · omega

/-- The uniform charge bound used for 421c. -/
theorem key_421c (hG : G.Connected) (hcard : 3 < Fintype.card V) (S I : Finset V)
    (hIt : ∀ s ∈ S \ I, ∃ t ∈ I, G.Adj s t ∧ G.indepNeighborsCard s ≤ G.indepNeighborsCard t) :
    ∃ m, (∀ s ∈ S \ I, G.indepNeighborsCard s - 1 ≤ m) ∧
      m ≤ (closedNbhd G (Mlambda G)).card - 3 := by
  obtain ⟨x0⟩ : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨v0, hv0⟩ := exists_mem_Mlambda G x0
  have hge := lambdaMax_succ_le_nu G hv0
  have hle := lambda_le_lambdaMax G
  by_cases hL1 : lambdaMax G ≤ 1
  · exact ⟨0, fun s _ => by have := hle s; omega, Nat.zero_le _⟩
  · by_cases htight : (closedNbhd G (Mlambda G)).card ≤ lambdaMax G + 1
    · by_cases hL2 : lambdaMax G = 2
      · exact (tight_lambda_two_false G hG hcard htight hL2).elim
      · refine ⟨lambdaMax G - 2, fun s hs => ?_, by omega⟩
        obtain ⟨t, -, hst, hlt⟩ := hIt s hs
        have hs_lt : G.indepNeighborsCard s < lambdaMax G := by
          by_contra hcon
          push Not at hcon
          have hsM : s ∈ Mlambda G := by
            rw [mem_Mlambda]
            have := hle s
            omega
          have htM : t ∈ Mlambda G := by
            rw [mem_Mlambda]
            have := hle t
            omega
          exact Mlambda_indep_of_tight G htight (by omega) hsM htM hst
        omega
    · exact ⟨lambdaMax G - 1, fun s _ => by have := hle s; omega, by omega⟩

/-- Strong form of 421c: `i ≤ 1 + (γ - 1) · (ν - 3)`. -/
theorem conjecture421c_strong (hG : G.Connected) (hcard : 3 < Fintype.card V) :
    G.indepDominationNumber ≤
      1 + (G.dominationNumber - 1) * ((closedNbhd G (Mlambda G)).card - 3) := by
  obtain ⟨S, hSdom, hScard⟩ := G.exists_isNDominatingSet_dominationNumber
  obtain ⟨I, hIS, hIind, hIt⟩ := exists_greedy_indep G (fun v => G.indepNeighborsCard v) S
  obtain ⟨x0⟩ : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  have hIne : 1 ≤ I.card := one_le_card_of_cover G S I hSdom x0 (fun s hs => by
    obtain ⟨t, ht, hst, -⟩ := hIt s hs
    exact ⟨t, ht, hst⟩)
  obtain ⟨m, hm, hmν⟩ := key_421c G hG hcard S I hIt
  have hν4 := four_le_nu G hG hcard
  have hcore := bollobas_cockayne_uniform G S I hSdom hIS hIind m (by
    intro s hs
    obtain ⟨t, htI, hst, -⟩ := hIt s hs
    refine ⟨t, htI, hst, fun X hXind hX => ?_⟩
    have h1 := charge_421c G hst X hXind hX
    have h2 := hm s hs
    omega)
  rw [hScard] at hcore
  exact arith_strong _ _ _ _ _ hcore hIne (by rw [← hScard]; exact card_le_card hIS) hmν
    (by omega)

/-- **WOWII Conjecture 421c.** -/
theorem conjecture421c (hG : G.Connected) (hcard : 3 < Fintype.card V) :
    (G.indepDominationNumber : ℤ) ≤
      (G.dominationNumber : ℤ) * (((closedNbhd G (Mlambda G)).card : ℤ) - 3) := by
  have hν4 := four_le_nu G hG hcard
  have hstrong := conjecture421c_strong G hG hcard
  have hγ := one_le_dominationNumber G hcard
  have hweak := strong_to_weak _ _ _ hstrong hγ (by omega)
  have h := (Nat.cast_le (α := ℤ)).2 hweak
  rw [Nat.cast_mul] at h
  have h3 : (((closedNbhd G (Mlambda G)).card - 3 : ℕ) : ℤ) =
      ((closedNbhd G (Mlambda G)).card : ℤ) - 3 := by
    omega
  rw [h3] at h
  exact h

end WrittenOnTheWallII.GraphConjecture421bc

namespace WrittenOnTheWallII.GraphConjecture421b

open Finset SimpleGraph

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/--
WOWII Conjecture 421b: if $G$ is a connected graph on $n > 3$ vertices, then
$i(G) \le \gamma(G) \cdot \lfloor |N_{\max}(e)| / 2 - 1 \rfloor$.
The inequality is stated in `ℤ` and the floor is taken in `ℚ`, so nothing is truncated.
-/
theorem conjecture421b (hG : G.Connected) (hcard : 3 < Fintype.card V) :
    (G.indepDominationNumber : ℤ) ≤
      (G.dominationNumber : ℤ) * ⌊((edgeNbhdMax G : ℚ) / 2 - 1)⌋ := by
  exact WrittenOnTheWallII.GraphConjecture421bc.conjecture421b G hG hcard

/--
A stronger form of WOWII Conjecture 421b:
$i(G) \le 1 + (\gamma(G) - 1)(\lfloor |N_{\max}(e)| / 2 \rfloor - 1)$
for every connected graph $G$ on $n > 3$ vertices. The statement is in `ℕ`. Under these
hypotheses $\gamma(G) \ge 1$ and $|N_{\max}(e)| \ge 4$, so neither subtraction truncates.
-/
theorem conjecture421b.variants.strong (hG : G.Connected) (hcard : 3 < Fintype.card V) :
    G.indepDominationNumber ≤ 1 + (G.dominationNumber - 1) * (edgeNbhdMax G / 2 - 1) := by
  exact WrittenOnTheWallII.GraphConjecture421bc.conjecture421b_strong G hG hcard

end WrittenOnTheWallII.GraphConjecture421b
namespace WrittenOnTheWallII.GraphConjecture421c

open Finset SimpleGraph

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/--
WOWII Conjecture 421c: if $G$ is a connected graph on $n > 3$ vertices, then
$i(G) \le \gamma(G)(|N[M_\lambda]| - 3)$. The inequality is stated in `ℤ`.
-/
theorem conjecture421c (hG : G.Connected) (hcard : 3 < Fintype.card V) :
    (G.indepDominationNumber : ℤ) ≤
      (G.dominationNumber : ℤ) * (((closedNbhd G (Mlambda G)).card : ℤ) - 3) := by
  exact WrittenOnTheWallII.GraphConjecture421bc.conjecture421c G hG hcard

/--
A stronger form of WOWII Conjecture 421c:
$i(G) \le 1 + (\gamma(G) - 1)(|N[M_\lambda]| - 3)$
for every connected graph $G$ on $n > 3$ vertices. The statement is in `ℕ`. Under these
hypotheses $\gamma(G) \ge 1$ and $|N[M_\lambda]| \ge 4$, so neither subtraction truncates.
-/
theorem conjecture421c.variants.strong (hG : G.Connected) (hcard : 3 < Fintype.card V) :
    G.indepDominationNumber ≤
      1 + (G.dominationNumber - 1) * ((closedNbhd G (Mlambda G)).card - 3) := by
  exact WrittenOnTheWallII.GraphConjecture421bc.conjecture421c_strong G hG hcard

end WrittenOnTheWallII.GraphConjecture421c
