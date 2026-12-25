# AI-assisted math proofs

This repository collects AI-assisted mathematical results with formal proofs in Lean 4.

I share the collection as its maintainer and make no claim to credit for the AI-generated mathematical arguments.

## Projects

Each project has a README that states its main results, links to the Lean
proofs, and records their verification status.

- [Context-free languages without Cesàro density](results/cesaro-density-cfl/README.md)
- [Nilpotent group automata are Turing complete](results/nilpotent-group-automata-are-turing-complete/README.md)
- [Groups with an EDT0L word problem are finite](results/edt0l-word-problem-finite-groups/README.md)
- [A solution to the Salomaa–Soittola support problem](results/rational-series-supports/README.md)
- [MIX is not an indexed language](results/marsh-conjecture/README.md)
- [Well-nested MCFLs form a proper subclass of MCFL ∩ IL](results/mcflwn-vs-mcfl-indexed/README.md)
- [Groups with a tree-adjoining word problem are virtually free](results/tree-adjoining-word-problem/README.md)
- [Groups with a well-nested multiple context-free word problem are virtually free](results/well-nested-word-problem/README.md)

## Shared Lean libraries

- [Well-nested multiple context-free grammars](libraries/well-nested-mcfg/README.md)
- [Polynomial growth of groups](libraries/polynomial-growth/README.md)
- [Tree-adjoining languages](libraries/tree-adjoining-languages/README.md)
- [Muller-Schupp implication](libraries/muller-schupp/README.md)
- [Grushko rank additivity](libraries/grushko-rank/README.md)
- [Invariant graph coloring](libraries/invariant-graph-coloring/README.md)

Run each result's build commands from its directory in a checkout of this
repository. The result packages resolve local dependencies under
`libraries/` and `results/` by relative paths.

## License

Unless otherwise noted, the code and documentation are available under the
[Apache License, Version 2.0](LICENSE). See [NOTICE](NOTICE) for third-party
attributions.
