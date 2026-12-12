# Nilpotent group automata are Turing complete

This is an AI-assisted result. [About this repository](../../README.md)

## Theorems

Let $\mathrm{RE}_\Sigma$ denote the class of recursively enumerable languages
over $\Sigma$. The language-class equalities below hold for every finite
alphabet $\Sigma$.

**Theorem 1 ([`NilpotentRegister.exists_finitelyGenerated_nilpotent_group_of_class_three`](NilpotentRegister/Consequences.lean#L11)).**
There exists a finitely generated nilpotent group $G$ of class $3$ such that
$\mathcal L_\Sigma(G)=\mathrm{RE}_\Sigma$. One can take $G=E\times E$, where $E$
is the two-generator group defined below.
[`NilpotentRegister.E.nilpotencyClass_eq_three`](NilpotentRegister/Register.lean#L199)

**Theorem 2 ([`NilpotentRegister.unitriangular_five_exists_blindGroupAutomaton_iff_isRecursivelyEnumerable`](NilpotentRegister/PairedSimulation.lean#L296)).**
$`\mathcal L_\Sigma(\mathrm{UT}_5(\mathbb Z))=\mathrm{RE}_\Sigma`$.
There exists a three-generator subgroup $`G_5\le\mathrm{UT}_5(\mathbb Z)`$ of
nilpotency class $`3`$ with $`\mathcal L_\Sigma(G_5)=\mathrm{RE}_\Sigma`$.
[`NilpotentRegister.exists_three_generator_subgroup_unitriangular_five`](NilpotentRegister/Consequences.lean#L22)

**Theorem 3 ([`NilpotentRegister.prod_exists_blindGroupAutomaton_iff_isRecursivelyEnumerable`](NilpotentRegister/Consequences.lean#L33)).**
Let $N$ be a finitely generated torsion-free nilpotent group of class at least
$3$. Then $\mathcal L_\Sigma(N\times N)=\mathrm{RE}_\Sigma$.

**Theorem 4 ([`NilpotentRegister.wordProblem_counterexample`](NilpotentRegister/Counterexample.lean#L68)).**
Let $G=E\times E$ and let $H=F_2$, the free group of rank two. The word problem
of $H$ is recognized by a blind group automaton over $G$. There is no
surjective homomorphism from a subgroup of $G$ onto a finite-index subgroup
of $H$. [Yuyama, §5, Question 2](https://t-yuyama.jp/pdfs/Groups-Whose-Word-Problems-Are-Accepted-by-Abelian-G-Automata.pdf#page=10)

## Definitions

**Definition ([`NilpotentRegister.BlindGroupAutomaton`](NilpotentRegister/BlindGroupAutomaton.lean#L11)).**
A *blind group automaton* over $`G`$ is defined as a nondeterministic finite
automaton with a register that starts at the identity of $G$. Each transition
reads one letter or $\varepsilon$ and right-multiplies the register by a fixed
group element.
Transition choices depend on the finite control and input.
A run accepts when it has read the whole input, reached a final state, and
returned the register to the identity. Let $\mathcal L_\Sigma(G)$ be the class
of languages over $\Sigma$ accepted in this model. [Kambites, §3](https://arxiv.org/pdf/math/0601061v2#page=3)
[`BlindGroupAutomaton.accepts`](NilpotentRegister/BlindGroupAutomaton.lean#L17)

**Definition ([`NilpotentRegister.unitriangular`](NilpotentRegister/IntegerMatrices.lean#L21)).**
Let $n$ be a nonnegative integer. The group $\mathrm{UT}_n(\mathbb Z)$ is defined
as the group of $n\times n$ upper triangular integer matrices with ones on
the diagonal.

**Definition ([`NilpotentRegister.E`](NilpotentRegister/Register.lean#L162)).**
Define the subgroup $E=\langle T,U\rangle$ of $\mathrm{UT}_4(\mathbb Z)$, where

$$
T=\begin{pmatrix}
1&1&1&0\\
0&1&2&0\\
0&0&1&0\\
0&0&0&1
\end{pmatrix},
\qquad
U=\begin{pmatrix}
1&0&0&0\\
0&1&0&0\\
0&0&1&1\\
0&0&0&1
\end{pmatrix}.
$$

Lean uses coordinates for $E$ and proves that they give the specified matrix
subgroup. [`E.equivMatrixGroup`](NilpotentRegister/Register.lean#L192)

**Definition ([`Language.IsRecursivelyEnumerable`](NilpotentRegister/Main.lean#L83)).**
A language over a finite alphabet is defined to be *recursively enumerable*
if its membership predicate is Mathlib's `REPred` after numbering the alphabet
by a bijection with a finite initial segment of the natural numbers.

**Definition ([`NilpotentRegister.freeGroupWordProblem`](NilpotentRegister/Counterexample.lean#L10)).**
The *word problem* of $F_2$ is defined as the language of words in the two free
generators and their formal inverses that evaluate to the identity.

## Background

Write $\mathcal L(G)$ for the family of languages over finite alphabets accepted
by blind $G$-automata. Let $\mathrm{REG}$, $\mathrm{CFL}$, and $\mathrm{RE}$ denote
the regular, context-free, and recursively enumerable language families.
Kambites identifies the languages accepted by automata over a fixed finitely
generated group as the rational transductions of its word problem
[1, Proposition 2].

- **Trivial and finite groups.** $`\mathcal L(\{1\})=\mathrm{REG}`$. For any finite
  $G$, the register value can be stored in the finite control, so
  $\mathcal L(G)=\mathrm{REG}$ [6, Proposition 2] [7, Fact 3.1].
- **$\mathbb Z$.** $\mathcal L(\mathbb Z)$ consists of the blind one-counter
  languages. The counter takes integer values, and its value is tested only
  for acceptance. $\mathrm{REG}\subsetneq\mathcal L(\mathbb Z)\subsetneq\mathrm{CFL}$
  [6, §1] [7, Facts 3.1–3.2].
- **$\mathbb Z^n$.** $\mathcal L(\mathbb Z^n)$ consists of the blind $n$-counter
  languages. These families form a strict hierarchy as $n$ increases, and
  for $n\ge2$ each is incomparable with $\mathrm{CFL}$. Any group with a
  finite-index subgroup isomorphic to $\mathbb Z^n$ has the same language family
  [6, Proposition 2 and Theorem 5] [7, Facts 3.3 and 3.5].
- **$F_n$ ($n\ge2$).** For a free group of rank $n$, $\mathcal L(F_n)=\mathrm{CFL}$
  [1, Theorem 7].
- **$F_n\times\mathbb Z^d$ ($n\ge2$, $d\ge1$).** Every accepted language is
  decidable. The defining graph of this right-angled Artin group is a transitive
  forest, so rational subset membership is decidable. For a fixed input word,
  the register products of runs reading that word and ending in a final state
  form a rational subset, and acceptance asks whether it contains the identity
  [2, Theorem 3.4].
- **$F_n\times F_n$ ($n\ge2$).** $\mathcal L(F_n\times F_n)=\mathrm{RE}$, with
  the rank-two case due to Mitrana and Stiebe. Inclusions of free groups give
  the same equality for $F_m\times F_n$ with $m,n\ge2$ [1, Theorem 8].
- **Special linear groups over $\mathbb Z$.**
  $\mathcal L(\mathrm{SL}_2(\mathbb Z))=\mathrm{CFL}$, and
  $\mathcal L(\mathrm{SL}_3(\mathbb Z))$ strictly contains $\mathrm{CFL}$.
  For $d\ge4$, $\mathcal L(\mathrm{SL}_d(\mathbb Z))=\mathrm{RE}$
  [7, Theorems 3.7, 3.8, and 3.15].
- **The integer Heisenberg group $\mathrm{UT}_3(\mathbb Z)$.** Its automata can
  recognize the non-context-free language $`\{x^p y^q z^{pq}\mid p,q\ge0\}`$
  [7, §3.2]. Rational subset membership is decidable in this group, so every
  accepted language is decidable [8, Theorem 3.9].
- **A fixed $\mathrm{UT}_d(\mathbb Z)$.** For some $d$, this group has a fixed
  rational subset with undecidable membership. Over a finite generating
  alphabet, the words evaluating into this subset form an undecidable language in
  $\mathcal L(\mathrm{UT}_d(\mathbb Z))$ [9, Theorem 5.2].

Zetzsche shows that the shuffle of two copies of the language
$`C=(\{a^n b^n\mid n\ge 0\}\{\#\})^*`$, over disjoint alphabets, generates all
recursively enumerable languages under rational transductions [2, Lemma 4.1].

For abelian $G$, Yuyama proves that if a $G$-automaton recognizes the word
problem of a finitely generated group $H$, then a subgroup of $G$ surjects
onto a finite-index subgroup of $H$. Question 2 asks whether such a surjection
can be obtained for more general $G$ and explicitly mentions nilpotent groups
[3, Theorem 3 and §5].

The Lean proof compiles Mathlib's stack machine for a partial recursive
semidecision procedure into a finite counter program. It stores the natural
counters as prime exponents and uses two signed counters to update the encoding.
Each $E$-register accumulates the squares of its counter values at zero tests.
Returning to the identity forces all recorded values to vanish. For the reverse
inclusion, the proof enumerates finite runs and checks their control states,
input, and register products.

The proof of Theorem 2 pairs the zero tests and records a single sum of
squared counter values. In Theorem 3, the construction of $E$ inside a
class-three quotient of $N$ uses the Lie bracket on the lower central
factors [4, §6.1]. Every subgroup of a finitely generated nilpotent group is
finitely generated [5, Proposition 2]. A finite generating set for the kernel
supplies the transitions used to lift the automata to $N\times N$.
For the reverse inclusion, a finite presentation gives an enumeration of the
words that evaluate to the identity.

## References

1. Mark Kambites, *Formal languages and groups as memory*. [arXiv:math/0601061](https://arxiv.org/abs/math/0601061v2)
2. Georg Zetzsche, *The Emptiness Problem for Valence Automata over Graph Monoids*. [arXiv:1710.07528](https://arxiv.org/abs/1710.07528v1)
3. Takao Yuyama, *Groups Whose Word Problems Are Accepted by Abelian G-Automata*, DLT 2023. [Accepted manuscript](https://t-yuyama.jp/pdfs/Groups-Whose-Word-Problems-Are-Accepted-by-Abelian-G-Automata.pdf)
4. Alexander I. Suciu and He Wang, *Cup products, lower central series, and holonomy Lie algebras*. [§6.1](https://arxiv.org/pdf/1701.07768#page=16)
5. Cornelia Druţu, *Geometry of Nilpotent and Solvable Groups*, Lecture 2. [Proposition 2](https://people.maths.ox.ac.uk/drutu/tcc/TCC-transp2.pdf#page=2)
6. Murray Elder, Mark Kambites, and Gretchen Ostheimer, *On groups and counter automata*. [arXiv:math/0611188](https://arxiv.org/abs/math/0611188)
7. Özlem Salehi, Flavio D’Alessandro, and A. C. Cem Say, *Language classes associated with automata over matrix groups*. [Published article](https://www.numdam.org/item/10.1051/ita/2018017.pdf)
8. Corentin Bodart, *Membership problems in nilpotent groups*. [Published article](https://gcc.episciences.org/15515/pdf)
9. Markus Lohrey, *Rational subsets of unitriangular groups*. [Author manuscript](https://www.eti.uni-siegen.de/ti/veroeffentlichungen/14-nilpotent.pdf)

## Verification

Run these commands from this directory with the pinned Lean and Mathlib
versions in `lean-toolchain` and `lake-manifest.json`.

```sh
lake build
lake env lean NilpotentRegister/AxiomAudit.lean
```

The build passes with the pinned versions. The audited declarations for all
four theorems and the identification of $E$ with its matrix subgroup depend only
on `propext`, `Classical.choice`, and `Quot.sound`. Independent human review and
a systematic comparison with prior results on fixed nilpotent registers are
pending.
