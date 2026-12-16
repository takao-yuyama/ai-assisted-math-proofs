# Grushko rank additivity

`import GrushkoRank` provides
[`MarshallHall.GeneralGrushko.rank_coprod_eq_add`](Lean/GrushkoRank/RankAdditivity.lean#L442).
The rank of a binary free product of finitely generated groups is the sum
of their ranks.

The [well-nested word-problem project](../../results/well-nested-word-problem/README.md)
uses this theorem and the supporting free-product constructions. See
[NOTICE](NOTICE) for their source and license.

Run from this directory with the pinned Lean toolchain.

```sh
lake exe cache get
lake build
```

The build passed with Lean 4.34.1. The theorem uses `propext`,
`Classical.choice`, and `Quot.sound`.
