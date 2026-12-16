import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotAttachedFaces

/-! The black part of the actual flat augmented slice is the
lifted flat black wall order, using the same face incidences. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical CategoryTheory WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover
noncomputable section

variable {L V I : Type} {E : L → L → Prop} {X : Local E V} [Fintype L] [Finite V]
variable {o : V} {D : Finset (Hyperplane X)} {t : Mask X} {a : Hyperplane X}
variable (Z : I → Peripheral X)
local instance instDecidableEqHyperplane_wNMSQTDoubleDotFlatBlackLifts : DecidableEq (Hyperplane X) := Classical.decEq _

omit [Fintype L] [Finite V] in
/-- A lifted black face in the flat common slice determines the
corresponding lifted wall face. -/
theorem flat_black_of_augmented (u : AugmentedSite Z (o,0))
    (flat : isFlatCommonFace (D := D) (t := t) (a := a) Z u.face)
    (black : ¬ u.face.val.isRight) :
    ∃! w : Cube.WallSite (D := D) (t := t) o a,
      blackProjection Z (o,0) u = w.val.val ∧ u.face = original (t := 0) Z w.val.val.face := by
  obtain ⟨⟨⟨⟨A,fit⟩,kept⟩,fixed⟩,located⟩ := flat
  rcases A with B | R
  · have face_eq : u.face = original (t := 0) Z B := Subtype.ext located.symm
    have shadow : (blackProjection Z (o,0) u).face = B := congrArg (project Z) face_eq
    change Disjoint B.axes D at fixed
    change {a} ⊆ B.axes at kept
    have at_ : ∀ j ∈ D,B.sheet j = t j := by
      obtain ⟨s,sub,r⟩ := fit
      intro j hj
      have no : j ∉ s := fun h => Finset.disjoint_left.mp fixed (sub h) hj
      simpa only [Cube.corner,Pi.add_apply,bits,no,ite_false,add_zero] using r j hj
    let w : Cube.WallSite (D := D) (t := t) o a :=
      ⟨⟨blackProjection Z (o,0) u,shadow.symm ▸ fixed,shadow.symm ▸ at_⟩,
        shadow.symm ▸ Finset.singleton_subset_iff.mp kept⟩
    refine ⟨w,⟨rfl,?_⟩,?_⟩
    · rw [face_eq]
      exact congrArg (original (t := 0) Z) shadow.symm
    · rintro w' ⟨project_,_⟩
      exact Subtype.ext (Subtype.ext project_.symm)
  · exact False.elim (black (by rw [←located]; rfl))

omit [Fintype L] [Finite V] in
/-- A lifted flat wall face has an original black augmented
representative at the same coordinate. -/
theorem augmented_black_of_flat (w : Cube.WallSite (D := D) (t := t) o a) :
    ∃ u : AugmentedSite Z (o,0), blackProjection Z (o,0) u = w.val.val ∧
      u.face = original (t := 0) Z w.val.val.face ∧
      isFlatCommonFace (D := D) (t := t) (a := a) Z u.face := by
  let C := w.val.val.face
  obtain ⟨u,face,projection⟩ := augmented_site_of_projection Z (o,0) (original (t := 0) Z C) w.val.val rfl
  refine ⟨u,projection,face,?_⟩
  rw [face]
  have allowed : Cell.allowed Z D t (.inl C) := by
    refine ⟨∅,Finset.empty_subset _,fun j hj => ?_⟩
    change (C.sheet + bits X ∅) j = t j
    rw [bits_empty,add_zero]
    exact w.val.property.2 j hj
  exact ⟨⟨⟨⟨.inl C,allowed⟩,Finset.singleton_subset_iff.mpr w.property⟩,w.val.property.1⟩,rfl⟩

/-- Black face comparability in the augmented slice agrees with
comparability of its lifted wall faces. -/
theorem flat_black_le (sy : ∀ a b,E a b → E b a) (ir : ∀ a,¬E a a)
    (u v : AugmentedSite Z (o,0)) (w z : Cube.WallSite (D := D) (t := t) o a)
    (shape_u : u.face = original (t := 0) Z w.val.val.face)
    (shape_v : v.face = original (t := 0) Z z.val.val.face)
    (u_proj : blackProjection Z (o,0) u = w.val.val)
    (v_proj : blackProjection Z (o,0) v = z.val.val) : u ≤ v ↔ w ≤ z := by
  constructor
  · intro h
    have edge := projection_monotone Z (o,0) h
    rwa [u_proj,v_proj] at edge
  · intro h
    apply augmented_le_of_projected_le Z (o,0) sy ir
    · rw [shape_u,shape_v]
      exact Cell.Face.black (show w.val.val ≤ z.val.val from h).choose
    · rw [u_proj,v_proj]
      exact h

end
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage.flat_black_of_augmented
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage.flat_black_le
