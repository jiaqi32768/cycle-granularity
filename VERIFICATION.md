# Local mechanical verification

- Toolchain: Lean 4.37.1 (6be762c4573d467cf3159beda61a8e74cc269a36).
- Mathlib revision: 58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf, with exact dependencies in lake-manifest.json.
- Fresh project-source build against the pinned cached dependencies: exit 0, 2221 jobs, including 22 submitted Lean source modules. Challenge contains one deliberate theorem proof placeholder; all other production sources are free of sorry/admit/custom axioms.
- The `#print axioms CycleGranular.cycle_granular` audit reports exactly propext, Classical.choice, Quot.sound.
- Independent semantic audit compared the Challenge to HMP's source over ℂ, including the wrap incidence sign, realizable/nonrealizable weights, all n ≥ 3, and exactness in the physical degree.
- Local `lake comparator` (exact exports, all built-in primitive targets, same default kernel plus NanoDa and con-ron required by Palomar): exit 0, accepted. Statement comparison PASS, axioms PASS, all three kernels PASS. Con-ron accepted 10,910 declarations.
- The cloud does not allow bubblewrap to start a network namespace. For that reason the local run used explicit exports, not the integrated sandboxed build mode. Both exports were regenerated after a fresh project-source build and were byte-identical to the compared exports. This is a local export-based audit, not Palomar's hosted verification, and the named human should rerun the ordinary sandboxed script before submission.

Export SHA-256:
- Challenge: 7c29387a553b72393c1098a7668a012dd978ad945a3a8cfbf1f80330439f87bf
- Solution: f79bf3e3f730c2c638cc4c6db048a8223ea0402306d8775bb49bbc93cfd390b0
