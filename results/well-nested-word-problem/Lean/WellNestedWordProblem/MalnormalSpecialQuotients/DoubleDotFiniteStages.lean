import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotFiniteChambers
import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotRelativeStages

/-! The finite black model and finite local peripheral models
supply finitely many cells at each stage. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical
variable {L V I : Type} {E : L → L → Prop} {X : Local E V}
variable (Z : I → Peripheral X) [Finite L] [Finite V] [Finite I] [∀ i,Finite (Z i).W]
variable (D : Finset (Hyperplane X)) (t : Mask X)

instance stageFinite : Finite (Stage Z D t) := by
  let _ : Finite (Cell Z) := inferInstanceAs (Finite (Cube X ⊕ Red Z))
  exact inferInstanceAs (Finite {c : Cell Z // Cell.allowed Z D t c})

end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage
