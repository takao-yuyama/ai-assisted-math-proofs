import WellNestedWordProblem.MalnormalSpecialQuotients.LocalPathUniqueness

/-! A signed local path gives an incidence path whenever each
positive unit edge can be lifted to an incidence path. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.Development

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical

variable {L V W : Type} {E : L → L → Prop} (X : Local E V)
variable (f : V → W) (r : W → W → Prop)

theorem lifts_incidence_path
    (positive : ∀ a : L, ∀ {x y : V}, X.edge a x y → Relation.EqvGen r (f x) (f y))
    {x y : V} {word : Artin E} (path : Path X x word y) : Relation.EqvGen r (f x) (f y) := by
  induction path with
  | nil => exact .refl _
  | plus a _ e ih => exact .trans _ _ _ ih (positive a e)
  | minus a _ e ih => exact .trans _ _ _ ih (.symm _ _ (positive a e))

end WellNestedWordProblem.MalnormalSpecialQuotients.Development

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.Development.lifts_incidence_path
