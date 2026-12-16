import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotStabilizers

/-! A lifted component of a finite face order has finitely many
orbits under its own deck stabilizer. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover

open CategoryTheory
noncomputable section

variable {C : Type} [Preorder C] [Finite C] (P : C → Prop) (o : FreeGroupoid C)
variable (root : Slice P o)

/-- Representatives chosen by their finite cell downstairs are
already representatives under the stabilizer of one component. -/
theorem finite_component_orbits :
    ∃ A : Finset (Slice P o), (∀ a ∈ A,inPart P o a = inPart P o root) ∧
      ∀ v : Slice P o, inPart P o v = inPart P o root →
        ∃ a ∈ A, ∃ g ∈ (basedInclusion P o root).range, movedAt P o g a = v := by
  classical
  let Index := {c : C // ∃ u : Slice P o, u.val.face = c ∧ inPart P o u = inPart P o root}
  let pick (j : Index) : Slice P o := j.property.choose
  let A := (Set.finite_range pick).toFinset
  have occurrence (j : Index) : pick j ∈ A :=
    (Set.finite_range pick).mem_toFinset.mpr ⟨j,rfl⟩
  refine ⟨A,?_,?_⟩
  · intro u hu
    obtain ⟨j,rfl⟩ := (Set.finite_range pick).mem_toFinset.mp hu
    exact j.property.choose_spec.2
  · intro v hv
    let j : Index := ⟨v.val.face,v,rfl,hv⟩
    let u := pick j
    have same : u.val.face = v.val.face := j.property.choose_spec.1
    obtain ⟨g,moved⟩ := deck_between o (a := u.val) (b := v.val) same
    have eq : movedAt P o g u = v := Subtype.ext moved
    have fix : movePart o P g (inPart P o root) = inPart P o root := by
      have start : movePart o P g (inPart P o root) = movePart o P g (inPart P o u) :=
        congrArg (movePart o P g) j.property.choose_spec.2.symm
      have through : movePart o P g (inPart P o u) = inPart P o v := congrArg (inPart P o) eq
      exact start.trans (through.trans hv)
    exact ⟨u,occurrence j,g,(fixes_part P o g root).mp fix,eq⟩

end
end WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover.finite_component_orbits
