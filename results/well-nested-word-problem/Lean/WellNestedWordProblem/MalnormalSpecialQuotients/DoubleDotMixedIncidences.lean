import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotAugmentedDevelopment

/-! A lifted black face and the red cell with exactly that projected
lift have a mixed incidence in the augmented universal face cover. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical CategoryTheory WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover
noncomputable section

variable {L V I : Type} {E : L → L → Prop} {X : Local E V} [Finite L] [Finite V]
variable (Z : I → Peripheral X) (o : Sheets X)
variable (sy : ∀ a b,E a b → E b a) (ir : ∀ a,¬E a a)

include sy ir in
/-- Over a prescribed incidence the projection detects the whole face
relation, including the mixed case. -/
theorem augmented_le_of_projected_le (u v : AugmentedSite Z o)
    (face : u.face ≤ v.face) (projected : blackProjection Z o u ≤ blackProjection Z o v) : u ≤ v := by
  obtain ⟨_, read⟩ := (Cube.le_iff_coordinates sy ir _ _).mp projected
  exact (augmented_le_iff_coordinates Z o sy ir u v).mpr ⟨face,read⟩

omit [Finite L] [Finite V] in
def originalRed (i : I) (R : RedCube (Z i)) : Stage Z ∅ 0 :=
  ⟨.inr ⟨i,R⟩,trivial⟩

include sy ir in
/-- A red cell over the same original cube gives an actual mixed
incidence at every lift of the original cube. -/
theorem mixed_incidence_at (v : Site (Cube.Foot o)) (i : I) (R : RedCube (Z i))
    (face : v.face = R.base) :
    ∃ b r : AugmentedSite Z o, b.face = original (t := 0) Z v.face ∧ r.face = originalRed Z i R ∧
      blackProjection Z o b = v ∧ blackProjection Z o r = v ∧ b ≤ r := by
  obtain ⟨b,b_face,b_proj⟩ := augmented_site_of_projection Z o (original (t := 0) Z v.face) v rfl
  obtain ⟨r,r_face,r_proj⟩ := augmented_site_of_projection Z o (originalRed Z i R) v face.symm
  refine ⟨b,r,b_face,r_face,b_proj,r_proj,?_⟩
  apply augmented_le_of_projected_le Z o sy ir b r
  · rw [b_face,r_face]
    exact Cell.Face.attach i (face.symm ▸ Cube.Face.refl R.base)
  · rw [b_proj,r_proj]

end
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage.mixed_incidence_at
