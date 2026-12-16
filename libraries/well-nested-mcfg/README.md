# Well-nested multiple context-free grammars

`import WellNestedMCFG.Grammar` provides the finite grammar model,
derivation relation, language, and `WellNestedMCFG.IsWellNestedMCFL`.
`import WellNestedMCFG.NestedOrder` adds the interval-block property of
noncrossing body indices.

The grammar model follows the presentation cited by the
[well-nested word problem project](../../results/well-nested-word-problem/README.md#references).
The [Marsh project](../../results/marsh-conjecture/README.md) uses the same
definitions in its simulation by indexed grammars.

Run from this directory with the pinned Lean toolchain.

```sh
lake exe cache get
lake build
```

The build passed with Lean 4.34.1.
