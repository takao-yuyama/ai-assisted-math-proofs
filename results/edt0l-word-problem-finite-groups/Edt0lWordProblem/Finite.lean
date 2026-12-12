import Edt0lWordProblem.Regular

/-!
# The word problem of a finite group
-/

namespace Edt0lWordProblem

universe u

variable {X G : Type u} [Monoid G]

private def wordProblemDFA (ev : FreeMonoid X →* G) : DFA X G where
  step g a := g * ev (FreeMonoid.of a)
  start := 1
  accept := {1}

private theorem evalFrom_wordProblemDFA (ev : FreeMonoid X →* G) (g : G) (w : List X) :
    (wordProblemDFA ev).evalFrom g w = g * ev (FreeMonoid.ofList w) := by
  induction w generalizing g with
  | nil => simp
  | cons a w ih =>
    rw [DFA.evalFrom_cons, ih, FreeMonoid.ofList_cons, map_mul]
    exact mul_assoc _ _ _

/-- The word problem of an evaluation into a finite monoid is regular. -/
theorem isRegular_wordProblem_of_finite [Finite G] (ev : FreeMonoid X →* G) :
    (wordProblem ev).IsRegular := by
  refine Language.isRegular_iff.mpr ⟨G, Fintype.ofFinite G, wordProblemDFA ev, ?_⟩
  ext w
  rw [DFA.mem_accepts, DFA.eval, evalFrom_wordProblemDFA, mem_wordProblem]
  simp [wordProblemDFA]

/-- Every evaluation from a finite alphabet into a finite monoid has EDT0L word problem. -/
theorem isEDT0L_wordProblem_of_finite [Finite X] [Finite G] (ev : FreeMonoid X →* G) :
    IsEDT0L (wordProblem ev) :=
  isEDT0L_of_isRegular (isRegular_wordProblem_of_finite ev)

variable {H : Type u} [Group H]

/-- The finite-group direction of the EDT0L word-problem equivalence. -/
theorem hasEDT0LWordProblem_of_finite [Finite H] : HasEDT0LWordProblem H := by
  let ev : FreeMonoid H →* H := FreeMonoid.lift id
  exact ⟨H, inferInstance, ev, fun g => ⟨FreeMonoid.of g, rfl⟩, isEDT0L_wordProblem_of_finite ev⟩

end Edt0lWordProblem
