# Polynomial growth of groups

`import PolynomialGrowth.Basic` provides Cayley balls, growth functions,
and the predicate `PolynomialGrowth.HasPolynomialGrowth`.
`import PolynomialGrowth.Gromov` also provides
`PolynomialGrowth.hasPolynomialGrowth_iff_isVirtuallyNilpotent`
for finitely generated groups.

The library is used by the
[EDT0L](../../results/edt0l-word-problem-finite-groups/README.md) and
[well-nested MCFL](../../results/well-nested-word-problem/README.md)
classifications. See [NOTICE](NOTICE) for the upstream formalizations and
their revisions.

Run from this directory with the pinned Lean toolchain. The Gromov module
reports the axioms of its main theorem during the build.

```sh
lake exe cache get
lake build
```

The build passed with Lean 4.34.1. The main theorem uses
`propext`, `Classical.choice`, and `Quot.sound`.
