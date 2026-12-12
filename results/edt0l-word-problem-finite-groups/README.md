# Groups with an EDT0L word problem are finite

This is an AI-assisted result. [About this repository](../../README.md)

## Theorems

**Theorem ([`Edt0lWordProblem.finite_iff_hasEDT0LWordProblem`](Edt0lWordProblem/Main.lean#L11)).**
Let $G$ be a finitely generated group. Then the following are equivalent.

1. $G$ has an EDT0L word problem.
2. $G$ is finite.

## Definitions

**Definition ([`Edt0lWordProblem.wordProblem`](Edt0lWordProblem/Definitions.lean#L58)).**
Let $X$ be an alphabet and let $\operatorname{ev}:X^*\to G$ be a surjective
monoid homomorphism. The *word problem* for this generating alphabet is
defined as

```math
\{w\in X^* : \operatorname{ev}(w)=1_G\}.
```

**Definition ([`Edt0lWordProblem.IsEDT0L`](Edt0lWordProblem/Definitions.lean#L54)).**
Let $X$ be a finite terminal alphabet, $V$ a disjoint finite nonterminal
alphabet, and $I\in V$ a start symbol. A *table* is defined as a monoid
endomorphism of $`(X\cup V)^*`$ that fixes each letter of $`X`$. An *EDT0L
language* is defined by a finite set of tables and consists of the words
in $`X^*`$ obtained from $`I`$ by applying finite sequences of those tables
[2, Definition 3.1]. [`Edt0lWordProblem.System`](Edt0lWordProblem/Definitions.lean#L14)

**Definition ([`Edt0lWordProblem.HasEDT0LWordProblem`](Edt0lWordProblem/Definitions.lean#L65)).**
Let $G$ be a group. We say that $G$ *has an EDT0L word problem* if there exist
a finite alphabet $X$ and a surjective monoid homomorphism
$\operatorname{ev}:X^*\to G$ such that the word problem for
$\operatorname{ev}$ is an EDT0L language.

## Background

Ciobanu, Elder, and Ferov conjectured this equivalence [1, first clause of
Conjecture 8.2].
Bishop, Elder, Evetts, Gallot, and Levine ruled out the infinite cyclic group
and proved that a finitely generated group with EDT0L word problem is a torsion
group [2, Theorems C and D]. For a finite group, the word problem is regular
and therefore EDT0L.

The proof inserts markers and tracks the long pieces of a decoded EDT0L
derivation. It uses identity words indexed by a finite ternary tree and
exchanges parts of derivations to obtain a polynomial bound on word balls.
Gromov's theorem then gives a finite-index nilpotent subgroup [3, 4].
The torsion argument approximates a closed nowhere dense set of measure
$1/2$ by balanced words. Their derivations would yield a family of
interval unions whose mass in that set increases at a constant positive
rate. Local constancy on a smaller time interval rules this out.

## References

1. Laura Ciobanu, Murray Elder, and Michal Ferov, *Applications of L Systems
   to Group Theory*, International Journal of Algebra and Computation 28
   (2018), pp. 309–329. [Author manuscript](https://arxiv.org/pdf/1705.02809#page=19)
2. Alex Bishop, Murray Elder, Alex Evetts, Paul Gallot, and Alex Levine,
   *On Groups with EDT0L Word Problem*, International Journal of Algebra and
   Computation 36 (2026), pp. 425–486.
   [Paper](https://doi.org/10.1142/S0218196726500165) · [Author manuscript](https://arxiv.org/html/2505.20057)
3. M. Gromov, *Groups of Polynomial Growth and Expanding Maps*,
   Publications Mathématiques de l'IHÉS 53 (1981), pp. 53–78.
   [Paper](https://www.numdam.org/articles/10.1007/BF02698687/)
4. Ali Uyar, *Gromov's Polynomial Growth Theorem, Proved in Lean 4*.
   This project ports the Apache-2.0 version published by Left to Solve at
   commit `da2283dc5c09`. The growth definitions are adapted from Formal Conjectures.
   [Upstream Lean proof](https://github.com/lefttosolve2/open-math-agents/blob/da2283dc5c091b1bbcab9e6145d4e20dc5907db3/proofs/GromovPolynomialGrowth.GromovPolynomialGrowthTheorem.lean) ·
   [Upstream NOTICE](https://github.com/lefttosolve2/open-math-agents/blob/da2283dc5c091b1bbcab9e6145d4e20dc5907db3/NOTICE) ·
   [Upstream definitions](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjecturesForMathlib/Algebra/Group/GrowthFunction.lean) ·
   [Apache 2.0 license](LICENSE.Apache-2.0)

## Verification

Run these commands from this directory with the pinned Lean and Mathlib
versions in `lean-toolchain` and `lake-manifest.json`.

```sh
lake build
lake env lean Edt0lWordProblem/AxiomAudit.lean
```

The build passed. The axiom audit reported `propext`, `Classical.choice`,
and `Quot.sound` for the main theorem and the audited intermediate results.
Independent human review and comparison with prior results are pending.
