import Marsh.Aho1968
import Marsh.O2Reduction

/-! The word problem of ℤ × ℤ for the standard symmetric generating set
is not an indexed language. -/

namespace Marsh

open AhoNormalization O2Reduction

/-- A normalized indexed grammar with bounded terminal productions cannot
generate the word problem for the standard generators of ℤ × ℤ. -/
theorem not_derives_wordProblem {N F : Type*} [Finite N] [Finite F]
    (G : ReturnReplay.Grammar N F Generator) (start : N) (M : ℕ)
    (cap : ∀ a v, G (.finish a v) → v.length ≤ M) :
    ¬ (∀ w, ReturnReplay.Derives G start [] w ↔ groupValue w = 0) := by
  classical
  let := Fintype.ofFinite (ProductState N)
  intro language
  apply not_realizesMIX (ProductGrammar G) (false, start, false) M
    (fun _ _ h => product_terminal_bound cap h)
  intro w
  exact (derives_productGrammar_iff start [] w).trans ((language (encode w)).trans
    ((groupValue_eq_zero_iff_inO2 (encode w)).trans (inO2_encode_iff w)))

/-- The terminal generators and their inverses evaluate in the additive
group ℤ × ℤ. No finite Aho grammar generates exactly the words evaluating
to its identity. -/
theorem not_generates_wordProblem {N F : Type*} [Finite N] [Finite F]
    (S : AhoGrammar N F Generator) (start : N) :
    ¬ (∀ w, Generates S start [] w ↔ groupValue w = 0) := by
  intro language
  apply not_derives_wordProblem (Normal S) (original S start) 1
    (fun _ _ => terminal_bound)
  exact fun w => (language_iff S start [] w).symm.trans (language w)

theorem not_generates_inO2 {N F : Type*} [Finite N] [Finite F]
    (S : AhoGrammar N F Generator) (start : N) :
    ¬ (∀ w, Generates S start [] w ↔ InO2 w) := by
  intro h
  exact not_generates_wordProblem S start (fun w => (h w).trans (groupValue_eq_zero_iff_inO2 w).symm)

/-- The same word-problem statement for productions carrying independent
flag strings at the distinct nonterminal positions of one right-hand side. -/
theorem Aho1968.not_generates_wordProblem {N F : Type*} [Finite N] [Finite F]
    (G : Aho1968.Grammar N F Generator) (start : N) :
    ¬ (∀ w, Aho1968.Generates G start [] w ↔ groupValue w = 0) := by
  intro language
  apply Marsh.not_generates_wordProblem (Aho1968.compiled G) (.inl start)
  intro w
  exact (Aho1968.language_iff G start [] w).symm.trans (language w)

namespace Aho1968

theorem Tables.not_generates_wordProblem {N F : Type*} [Finite N] [Finite F]
    (H : Tables N F Generator) :
    ¬ (∀ w, Generates H.rules H.start [] w ↔ groupValue w = 0) :=
  Aho1968.not_generates_wordProblem H.rules H.start

end Aho1968

#print axioms Aho1968.not_generates_wordProblem
#print axioms not_generates_wordProblem
#print axioms not_generates_inO2

end Marsh
