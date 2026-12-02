# Lean proofs for Graffiti.pc conjectures 421b, 421c, 431a and 255

This repository contains Lean 4 proofs of results on four conjectures from
E. DeLaViña's *Written on the Wall II* (conjectures of the program Graffiti.pc).
It is laid out for the [Palomar registry](https://palomar-registry.org/): each result
has a small `Challenge` module that states it, a `Solution` module that proves it, a
Comparator configuration and a `formalization.yaml`.

| Result | Challenge | Solution | Comparator | Metadata |
|---|---|---|---|---|
| 421b and 421c are true, with stronger forms | `WOWII421bc/Challenge.lean` | `WOWII421bc/Solution.lean` | `comparator-421bc.json` | `metadata/421bc/formalization.yaml` |
| 431a is false (both readings of \|Tmin(G)\|) | `WOWII431a/Challenge.lean` | `WOWII431a/Solution.lean` | `comparator-431a.json` | `metadata/431a/formalization.yaml` |
| 255: the corrected bound \|C\| ≤ (γ_t − 1)·max\|N(e)\| | `WOWII255/Challenge.lean` | `WOWII255/Solution.lean` | `comparator-255.json` | `metadata/255/formalization.yaml` |

The statements have the same names and types as the corresponding declarations of
[Formal Conjectures](https://github.com/google-deepmind/formal-conjectures)
(`FormalConjectures/WrittenOnTheWallII/GraphConjecture{421b,421c,431a,255}.lean`). The few
definitions they need from `FormalConjecturesForMathlib` (domination numbers, local
independence, the Havel–Hakimi residue and triangle counts) are copied into each
Challenge, so that every Challenge imports Mathlib only.

The proofs use only the axioms `propext`, `Classical.choice` and `Quot.sound`; there is
no `sorry` and no `native_decide` outside the Challenge modules.

## Sources

- A. Manrique de Lara Martín, *Graffiti.pc Conjectures 421b and 421c are true* (2026),
  [doi:10.5281/zenodo.24652040](https://doi.org/10.5281/zenodo.24652040).
- A. Manrique de Lara Martín, *On Graffiti.pc Conjectures 431a, 431b and 431c: minimal
  counterexamples and a formal disproof* (2026),
  [doi:10.5281/zenodo.24558425](https://doi.org/10.5281/zenodo.24558425). The
  counterexample `I?bnVrwyW` is due to the AI Village Graffiti verification worklog.
- A. Manrique de Lara Martín, *Smallest counterexamples and unbounded families for
  Graffiti.pc Conjectures 108, 255, 382c and 393d* (2026),
  [doi:10.5281/zenodo.24569378](https://doi.org/10.5281/zenodo.24569378). The covering
  argument is due to T. Newton,
  [doi:10.5281/zenodo.24427699](https://doi.org/10.5281/zenodo.24427699).

Each `formalization.yaml` lists the sources, prior formalizations and the role of AI
assistance in detail.

## Building

```bash
lake exe cache get
lake build
```

Lean `v4.35.0`, Mathlib `v4.35.0`.

## Licence

Apache-2.0 (see `LICENSE`). The definitions copied from Formal Conjectures are also
Apache-2.0.
