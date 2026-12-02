module

public import Mathlib

@[expose] public section

/-!
# Written on the Wall II, Conjectures 421b and 421c

This file states WOWII Conjectures 421b and 421c of Graffiti.pc
(E. DeLaViña, *Written on the Wall II*), each with a stronger variant.
All four statements are proved in `WOWII421bc/Solution.lean`.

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

end SimpleGraph

namespace WrittenOnTheWallII.GraphConjecture421b

open Finset SimpleGraph

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- `ε(G)`: the maximum over edges `uv` of `|N(u) ∪ N(v)|` (this set contains `u` and `v`),
and `0` if there are no edges. -/
def edgeNbhdMax : ℕ :=
  ((univ ×ˢ univ).filter (fun p : V × V => G.Adj p.1 p.2)).sup
    (fun p => (G.neighborFinset p.1 ∪ G.neighborFinset p.2).card)

/--
WOWII Conjecture 421b: if $G$ is a connected graph on $n > 3$ vertices, then
$i(G) \le \gamma(G) \cdot \lfloor |N_{\max}(e)| / 2 - 1 \rfloor$.
The inequality is stated in `ℤ` and the floor is taken in `ℚ`, so nothing is truncated.
-/
theorem conjecture421b (hG : G.Connected) (hcard : 3 < Fintype.card V) :
    (G.indepDominationNumber : ℤ) ≤
      (G.dominationNumber : ℤ) * ⌊((edgeNbhdMax G : ℚ) / 2 - 1)⌋ := by
  sorry

/--
A stronger form of WOWII Conjecture 421b:
$i(G) \le 1 + (\gamma(G) - 1)(\lfloor |N_{\max}(e)| / 2 \rfloor - 1)$
for every connected graph $G$ on $n > 3$ vertices. The statement is in `ℕ`. Under these
hypotheses $\gamma(G) \ge 1$ and $|N_{\max}(e)| \ge 4$, so neither subtraction truncates.
-/
theorem conjecture421b.variants.strong (hG : G.Connected) (hcard : 3 < Fintype.card V) :
    G.indepDominationNumber ≤ 1 + (G.dominationNumber - 1) * (edgeNbhdMax G / 2 - 1) := by
  sorry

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

/--
WOWII Conjecture 421c: if $G$ is a connected graph on $n > 3$ vertices, then
$i(G) \le \gamma(G)(|N[M_\lambda]| - 3)$. The inequality is stated in `ℤ`.
-/
theorem conjecture421c (hG : G.Connected) (hcard : 3 < Fintype.card V) :
    (G.indepDominationNumber : ℤ) ≤
      (G.dominationNumber : ℤ) * (((closedNbhd G (Mlambda G)).card : ℤ) - 3) := by
  sorry

/--
A stronger form of WOWII Conjecture 421c:
$i(G) \le 1 + (\gamma(G) - 1)(|N[M_\lambda]| - 3)$
for every connected graph $G$ on $n > 3$ vertices. The statement is in `ℕ`. Under these
hypotheses $\gamma(G) \ge 1$ and $|N[M_\lambda]| \ge 4$, so neither subtraction truncates.
-/
theorem conjecture421c.variants.strong (hG : G.Connected) (hcard : 3 < Fintype.card V) :
    G.indepDominationNumber ≤
      1 + (G.dominationNumber - 1) * ((closedNbhd G (Mlambda G)).card - 3) := by
  sorry

end WrittenOnTheWallII.GraphConjecture421c
