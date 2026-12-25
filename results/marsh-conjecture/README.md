# MIX is not an indexed language

This is an AI-assisted result. [About this repository](../../README.md)

## Theorems

**Theorem ([`Marsh.Aho1968.Tables.not_generates_mix`](Marsh/Aho1968.lean#L357)).**
The language MIX is not an indexed language. That is, for every indexed grammar
$G$ over the terminal alphabet $`\{a,b,c\}`$, its generated language satisfies
$`L(G)\ne\mathrm{MIX}`$.

**Corollary ([`Marsh.Aho1968.Tables.not_generates_wordProblem`](Marsh/O2Theorem.lean#L55)).**
The word problem of $`\mathbb{Z}^2`$ over the standard symmetric generating
alphabet is not an indexed language.

**Corollary ([`Marsh.not_isWellNestedMCFL_mix`](Marsh/WellNestedCorollaries.lean#L9)).**
MIX is not a well-nested multiple context-free language. This is the
Kanazawa–Salvati conjecture [1, Section 1.1.4].

**Corollary ([`Marsh.not_isWellNestedMCFL_wordProblem`](Marsh/WellNestedCorollaries.lean#L22)).**
The word problem of $`\mathbb{Z}^2`$ over the standard symmetric generating
alphabet is not a well-nested multiple context-free language.

## Definitions

**Definition ([`Marsh.BalancedGrammar.InMIX`](Marsh/BalancedGrammar.lean#L25)).**
Let $|w|_x$ denote the number of occurrences of the letter $x$ in a word $w$.
The language *MIX* is defined by

```math
\mathrm{MIX}=\{w\in\{a,b,c\}^*\mid |w|_a=|w|_b=|w|_c\}.
```

**Definition ([`Marsh.Aho1968.Tables`](Marsh/Aho1968.lean#L33)).**
Let $N$, $F$, and $\Sigma$ be finite alphabets of nonterminals, indices, and
terminals. An *indexed grammar* is defined by a start symbol in $N$, a finite
list of ordinary productions, and a finite table of index productions for
each index in $F$. A nonterminal occurrence carries a stack of indices.
An ordinary production gives each new nonterminal a copy of that stack
with its own prescribed index prefix. An index production consumes the
specified top index and copies the remaining stack to each new nonterminal.

**Definition ([`Marsh.Aho1968.Generates`](Marsh/Aho1968.lean#L68)).**
Let $G$ be an indexed grammar. A terminal word is defined to be *generated
from a nonterminal and index stack* if finitely many production steps
derive it starting there. Each step rewrites one nonterminal occurrence.
The *generated language* $L(G)$ is the set of words generated from the
start symbol with an empty index stack.

**Definition ([`Marsh.O2Reduction.wordProblem`](Marsh/O2Reduction.lean#L33)).**
Let $x$ and $y$ denote the standard basis vectors of $`\mathbb{Z}^2`$ and
let $\bar x$ and $\bar y$ denote their negatives. The *word problem* of
$`\mathbb{Z}^2`$ over this alphabet is defined as

```math
O_2=\{w\in\{x,\bar x,y,\bar y\}^*\mid
|w|_x=|w|_{\bar x},\quad |w|_y=|w|_{\bar y}\}.
```

**Definition ([`WellNestedMCFG.IsWellNestedMCFL`](../../libraries/well-nested-mcfg/WellNestedMCFG/Grammar.lean#L88)).**
Let a multiple context-free grammar assign each nonterminal a positive
*dimension*, the length of its tuples. The start nonterminal has dimension
one. The *dimension* of the grammar is defined as the maximum of its
nonterminal dimensions [1, Section 2.3].
A rule is defined to be *well-nested* if each child's components occur exactly
once and in order across the head tuple, with no subsequence of four
components whose child indices are $i,j,i,j$ for distinct $i$ and $j$.
A language is defined to be *well-nested multiple context-free* if a finite
grammar with only well-nested rules generates it.

## Notes

Marsh conjectured that MIX is outside the class of indexed languages [2].
The formalization uses Aho's definition of indexed grammars [3, Section 2].
Kanazawa and Salvati proved that MIX is outside the class of tree-adjoining
languages [4].

The proof normalizes the productions and uses successful derivations to
obtain families of arcs on a radial curve. At each rational observation time,
the arcs' parameter intervals have disjoint interiors and total length equal
to the observation time. Their chord vectors sum to zero. Each arc is
contained in a single arc at any later observation time. The grammar bounds
the number of distinct chord vectors at each time.
A radial curve that rules out a family with these properties gives the
contradiction.
[Normalization](Marsh/AhoNormalization.lean#L230) · [Arc families](Marsh/GrammarChain.lean#L45) ·
[Geometric obstruction](Marsh/GeometricInduction.lean#L29)

Gilman noted the open question of whether $O_2$ is indexed [5] (see [4, p. 667,
note 3]). Elder conjectured that $O_2$ is not indexed [6]. To derive this from
the result about MIX, the Lean proof uses a finite-state transducer for the
encoding $`a\mapsto x,\ b\mapsto y,\ c\mapsto\bar x\bar y`$.
[Transducer and reduction](Marsh/O2Reduction.lean)

Salvati proved that MIX and $O_2$ are 2-MCFLs and conjectured that both lie
outside the well-nested class [7]. Every well-nested multiple context-free
language is indexed [8]. The Lean proof compiles a well-nested MCFG of any
dimension into an equivalent finite indexed grammar in binary push/pop form,
which gives the last two corollaries.
[Grammar conversion](Marsh/WellNested/IndexedSimulation.lean#L146)

## References

1. Takao Yuyama, *On the Kanazawa–Salvati Conjecture* (2026).
   [arXiv:2609.13871](https://arxiv.org/abs/2609.13871)
2. William Marsh, *Some conjectures on indexed languages*, 1985 conference
   abstract, *Journal of Symbolic Logic* 51(3) (1986), p. 849.
   [Meeting report](https://doi.org/10.2307/2274046)
3. Alfred V. Aho, *Indexed Grammars—An Extension of Context-Free Grammars*,
   *Journal of the ACM* 15(4) (1968), pp. 647–671.
   [Paper](https://doi.org/10.1145/321479.321488)
4. Makoto Kanazawa and Sylvain Salvati, *MIX Is Not a Tree-Adjoining Language*,
   ACL 2012, pp. 666–674. [Paper](https://aclanthology.org/P12-1070/)
5. Robert H. Gilman, *Formal languages and their application to combinatorial
   group theory*, in *Groups, Languages, Algorithms*, Contemporary Mathematics
   378, American Mathematical Society (2005), pp. 1–36.
   [Paper](https://doi.org/10.1090/conm/378/07009)
6. Murray Elder, *G-automata, counter languages and the Chomsky hierarchy*,
   Conjecture 8 in the [author version](https://arxiv.org/abs/math/0508166).
7. Sylvain Salvati, *MIX is a 2-MCFL, and the word problem in Z² is captured
   by the IO and the OI hierarchies*, *Journal of Computer and System Sciences*
   81(7) (2015), pp. 1252–1277, especially Section 5.
   [Paper](https://doi.org/10.1016/j.jcss.2015.03.004)
8. Makoto Kanazawa and Sylvain Salvati, *The Copying Power of Well-Nested
   Multiple Context-Free Grammars*, LATA 2010, pp. 344–355.
   [Paper](https://makotokanazawa.ws.hosei.ac.jp/publications/copying_splncs.pdf)

## Verification

Run from this directory in a checkout of the repository with
[Elan](https://github.com/leanprover/elan) installed.

```sh
lake exe cache get
lake build
lake env lean Marsh/AxiomAudit.lean
lake env leanchecker -v Marsh.Aho1968
lake env leanchecker -v Marsh.O2Theorem
lake env leanchecker -v Marsh.WellNested.IndexedSimulation
lake env leanchecker -v Marsh.WellNestedCorollaries
```

The build, kernel replays, and axiom audit passed with the pinned versions.
The main theorem, the three corollaries, and the grammar simulation use only
`propext`, `Classical.choice`, and `Quot.sound`. Independent human review and
priority verification are pending.
