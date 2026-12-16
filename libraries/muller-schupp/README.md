# Muller-Schupp implication

`import MullerSchupp` provides
[`MullerSchupp.isVirtuallyFree_of_isContextFree`](Lean/MullerSchuppWords.lean#L8).
For a finite symmetric marking, a group with a context-free word problem
has a free subgroup of finite index. The statement uses
[`MullerSchupp.GroupComparisons.GroupLaw`](Lean/GroupComparisons.lean) and
[`MullerSchupp.CenterGeometry.Marking`](Lean/CenterGeodesic.lean#L16).

The library uses the Lean standard library. It is a dependency of the
[tree-adjoining languages library](../tree-adjoining-languages/README.md) and the
[well-nested word-problem project](../../results/well-nested-word-problem/README.md).
For the classical context, see David E. Muller and Paul E. Schupp,
[*Groups, the Theory of Ends, and Context-Free Languages*](https://doi.org/10.1016/0022-0000%2883%2990003-X),
*Journal of Computer and System Sciences* 26 (1983), pp. 295–310.

Run `lake build` from this directory with the pinned Lean toolchain.
The build passed with Lean 4.34.1. The theorem uses `propext`,
`Classical.choice`, and `Quot.sound`.
