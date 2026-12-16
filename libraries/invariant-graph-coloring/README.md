# Invariant graph coloring

`import InvariantGraphColoring` provides
[`InvariantGraphColoring.exists_invariant_proper_coloring_measure`](Lean/InvariantGraphColoring/InvariantMeasure.lean#L15).
For a countable simple graph of maximum degree at most `k`, it gives a
probability measure on assignments of `k + 1` colors to the vertices. The
measure is invariant under all graph automorphisms and gives probability one
to proper colorings.

The [well-nested word-problem project](../../results/well-nested-word-problem/README.md)
uses the measure in its wall-coloring argument. For the mathematical
background, see Section 5 of Ian Agol,
[*The Virtual Haken Conjecture*](https://arxiv.org/abs/1204.2810).

Run from this directory with the pinned Lean toolchain.

```sh
lake exe cache get
lake build
```

The build passed with Lean 4.34.1. The theorem uses `propext`,
`Classical.choice`, and `Quot.sound`.
