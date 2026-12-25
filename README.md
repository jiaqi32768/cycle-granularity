# Granularity of cycle graph Lie algebras

Author and responsible maintainer: Jiaqi Lyu. Repository: https://github.com/jiaqi32768/cycle-granularity

Formal proof of Conjecture 6.3 of Philip Hanlon, Alex Moon and GaYee Park, [*On the Homology of two-step nilpotent Lie algebras indexed by trees*](https://arxiv.org/abs/2612.37901v1), §6 (22 December 2026).

**Theorem.** For every finite simple cycle on n ≥ 3 vertices and every vertex weight in the Chevalley–Eilenberg chain complex of its graph Lie algebra over ℂ, homology in that weight is nonzero in at most one homological degree. The degree may depend on the weight. A weight with zero homology is included.

The formal declaration is `CycleGranular.cycle_granular` in `Solution.lean`. The exact specification is independently stated in `Challenge.lean`, which uses only Lean and trusted Mathlib imports. Its single deliberate proof placeholder is the challenge theorem. No definitions are left to the solution. The entire proof lives in this repository. There are no proof placeholders in the solution or its dependencies.

## Explanation of the coordinate model and proof

A basis element of the CE weight summand is a wedge of edge and vertex generators. If S is its selected edge set, the vertex generator at i occurs precisely when μᵢ − deg_S(i) = 1; admissibility requires this quantity to be 0 or 1 at every i. Thus the fixed-weight basis is exactly parametrized by admissible S. For W = ∑μᵢ the original wedge degree is W−|S|. `Core.lean` defines the actual CE coordinate boundary, using the ordered exterior basis with edges first and vertices second, and the bracket of endpoint vertices in increasing order. Each coefficient includes the number of selected vertices strictly between the endpoints, *including the wrap edge*. The coordinate functions are zero on all inadmissible sets and on sets outside the finite universe, so they represent exactly the finite-dimensional CE chain spaces, not arbitrary extra chains. The statement that all cycles are boundaries in every other degree is equivalent to homology vanishing there.

`CEGauge.lean` proves wedge-degree identification, legality of a bracket insertion precisely when its endpoint vertex generators are selected, and the diagonal sign conjugacy from the actual CE differential to the signed edge-addition differential. It is not an assumed signless model. `CubeSquare.lean` proves the signed square-zero identity on order-convex families.

Each vertex of weight two imposes the requirement that at least one incident edge is selected. `ArbitraryExpansion.lean` proves a homotopy-equivalence lemma: split that vertex into two consecutive vertices of weight one and add a fresh middle edge. The old complex embeds as the states in which the middle edge is absent and at least one exterior edge is present. The quotient has both exterior edges absent and the middle edge freely toggled; an explicit signed homotopy contracts it. `SplitCycle.lean` and `ExpandCycle.lean` prove that this construction matches the actual cycle, including the cyclic seam and the decrease by one in the number of weight-two vertices.

After all subdivisions the remaining weights are 0, 1, or 3 (or the fiber is empty). Weight zero forces both incident edges absent, weight three forces both present, and weight one forbids simultaneous presence. Remove the forced present and absent edges, allowing only free edge sites. `Terminal.lean` identifies this resulting family exactly, and `Forced.lean` provides the signed transport and degree shift. The remaining free selections are independent sets of a cycle with a mask of forbidden sites. The `HMPUniform*`, `HMPMasked*`, `Relabel` and `HMPRotation` modules establish concentration for every mask through explicit signed independence-path and cycle recurrences. `Main.lean` completes strong induction and transports the result back to the original CE complex.

The formal claim is concentration over ℂ only, namely the full original conjecture. This repository does not formally certify integral torsion-freeness, the additional multiplicity table in the informal manuscript, the total rank formula, or the wider classification of granular graphs.

## Build and check

Install elan and the exact version specified by `lean-toolchain` (Lean 4.37.1). This repository contains a pinned `lake-manifest.json`. From the root:

```sh
lake exe cache get
lake build
printf 'import Solution\n#print axioms CycleGranular.cycle_granular\n' | lake env lean --stdin
bash scripts/verify-comparator.sh
```

Only the three standard Lean axioms occur in the named proof: `propext`, `Classical.choice`, `Quot.sound`. The standard sandboxed Comparator script expects Linux with bubblewrap. The GitHub Actions workflow runs on pushes and can also be launched manually. The local audit used independently compiled exact exports because the cloud environment could not start bubblewrap; see `VERIFICATION.md`. The local comparison is not Palomar registry certification.

## Sources and credit

- Philip Hanlon, Alex Moon and GaYee Park, [arXiv:2612.37901v1](https://arxiv.org/abs/2612.37901v1), precise conjecture and definitions.
- Jakob Jonsson, *Simplicial Complexes of Graphs*, Springer LNM 1928 (2008), older bounded-degree graph complex perspective.
- Dmitry Kozlov, *Combinatorial Algebraic Topology*, Springer (2008), classical path/cycle independence complexes.
- Related graph Lie algebra work: Aldi et al., [arXiv:2402.14188](https://arxiv.org/abs/2402.14188). Related physics: Nicolai's model and La–Schoutens–Shadrin, [arXiv:1808.02754](https://arxiv.org/abs/1808.02754). The aggregate periodic ground-state counts are not claimed as novel here.

AI tools made substantive contributions to problem selection, proof development, Lean formalization, and independent internal checking. Jiaqi Lyu directed this research and authorized public release under the Apache-2.0 license. The mathematical and formalization reviews described here are AI-assisted and mechanical; no independent human specialist review is claimed. No endorsement, journal review, or registry acceptance is claimed.
