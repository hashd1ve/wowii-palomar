module

public import Mathlib

@[expose] public section

/-!
# A corrected form of Written on the Wall II, Conjecture 255

WOWII Conjecture 255 of Graffiti.pc (E. DeLaViña, *Written on the Wall II*), announced on
23 February 2007, states: "If G is a simple connected graph, then
γ_t(G) ≥ 2*|C|/[maximum of {N(e): e an edge of G}], where C is the set of vertices that are
centers of G." It is false; the least order of a counterexample is eleven.

This file states the corrected bound $|C| \le (\gamma_t(G) - 1) \cdot \max_e |N(e)|$ for every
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
  sorry

end WrittenOnTheWallII.GraphConjecture255
