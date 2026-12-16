import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotWallVertices
import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotRedEdgeRestriction

/-! Every lifted mixed face incidence on a wall contains the mixed
incidence of a black wall vertex with the red edge directly over it. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical CategoryTheory WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover
noncomputable section

variable {L V I : Type} {E : L → L → Prop} {X : Local E V} [Fintype L] [Finite V]
variable {o : V} {D : Finset (Hyperplane X)} {t : Mask X} {a : Hyperplane X}
variable (Z : I → Peripheral X)

/-- Shrinking the black face to its initial wall edge also shrinks
the attaching red face to the corresponding actual red edge. -/
theorem mixed_incidence_reduces (sy : ∀ a b,E a b → E b a) (ir : ∀ a,¬E a a)
    (k : Cube.WallSite (D := D) (t := t) o a) (i : I) (R : RedCube (Z i))
    (u v : AugmentedSite Z (o,0))
    (black : u.face = original (t := 0) Z k.val.val.face)
    (red : v.face = originalRed Z i R)
    (black_lift : blackProjection Z (o,0) u = k.val.val) (inc : u ≤ v) :
    ∃ x : Cube.WallSite (D := D) (t := t) o a, ∃ S : RedCube (Z i),
      ∃ u' v' : AugmentedSite Z (o,0),
        Cube.WallVertex x ∧ x ≤ k ∧ RedCube.Face S R ∧
        Cube.coordinate x.val.val = Cube.coordinate k.val.val ∧
        u'.face = original (t := 0) Z x.val.val.face ∧ v'.face = originalRed Z i S ∧
        blackProjection Z (o,0) u' = x.val.val ∧ blackProjection Z (o,0) v' = x.val.val ∧
        u' ≤ v' ∧ u' ≤ u ∧ v' ≤ v := by
  have shadow := projection_monotone Z (o,0) inc
  rw [black_lift] at shadow
  have red_base : (blackProjection Z (o,0) v).face = R.base := congrArg (project Z) red
  have face : Cube.Face k.val.val.face R.base := red_base ▸ shadow.choose
  obtain ⟨y,edge,_,x,shape,coord,sub⟩ := Cube.lower_wall_line sy ir k
  let e₀ := k.val.val.face.edge (Finset.empty_subset _) k.property (Finset.notMem_empty _)
  obtain ⟨S,inside,base⟩ := RedCube.red_face_above_initial_edge R k.val.val.face face a k.property e₀
  have exactly_base := base.trans (Cube.line_eq_of_initial rfl e₀ edge)
  obtain ⟨u',v',u_face,v_face,u_proj,v_proj,smaller⟩ :=
    mixed_incidence_at Z (o,0) sy ir x.val.val i S (shape.trans exactly_base.symm)
  refine ⟨x,S,u',v',⟨_,y,edge,shape⟩,sub,inside,coord,u_face,v_face,u_proj,v_proj,smaller,?_,?_⟩
  · apply augmented_le_of_projected_le Z (o,0) sy ir
    · rw [u_face,black]
      exact Cell.Face.black (show Cube.Face x.val.val.face k.val.val.face from (show x.val.val ≤ k.val.val from sub).choose)
    · rw [u_proj,black_lift]
      exact sub
  · apply augmented_le_of_projected_le Z (o,0) sy ir
    · rw [v_face,red]
      exact Cell.Face.red i inside
    · rw [v_proj]
      exact le_trans (show x.val.val ≤ k.val.val from sub) shadow

end
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage.mixed_incidence_reduces
