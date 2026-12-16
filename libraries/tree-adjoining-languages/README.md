# Tree-adjoining languages

The library provides two main entry modules.

- `TreeAdjoiningEquivalence` for the equivalence between tree-adjoining
  and head grammars.
- `TALMonoidClassification` for the classification over finite monoid
  generating alphabets.

The classification uses the [Muller-Schupp library](../muller-schupp/README.md)
for the implication from a context-free word problem to virtual freeness.
`import TreeAdjoiningLanguages` loads these developments together. They are
used by the
[tree-adjoining](../../results/tree-adjoining-word-problem/README.md)
and [well-nested MCFL](../../results/well-nested-word-problem/README.md)
word-problem projects.

Run `lake build` from this directory with the pinned Lean toolchain. The
build passed with Lean 4.34.1.
