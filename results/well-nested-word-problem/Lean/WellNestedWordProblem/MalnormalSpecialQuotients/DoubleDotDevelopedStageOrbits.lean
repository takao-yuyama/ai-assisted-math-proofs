import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotFlatLabelAction
import WellNestedWordProblem.MalnormalSpecialQuotients.LiftedComponentOrbits
import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotFiniteStages

/-! The developed support in any lifted component of a finite
augmented face order is at bounded Hausdorff distance from the
orbit of its based image. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical CategoryTheory WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover WellNestedWordProblem.MalnormalSpecialQuotients.Development
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.MalnormalSpecialQuotients.Superconvex
noncomputable section

variable {L V I : Type} [Fintype L] [Finite V]
variable {E : L → L → Prop} {X : Local E V} {o : V}
variable (Z : I → Peripheral X)
variable (P : Stage Z ∅ 0 → Prop)

private abbrev foot := AugmentedFoot Z (X := X) (o,0)
private abbrev Deck := End (Cube.Foot (X := X) (o,0))

abbrev AugmentedSlice := Slice P (foot (o := o) Z)

def developedBasedImage (u : AugmentedSlice (o := o) Z P) : Subgroup (Deck (X := X) (o := o)) :=
  (basedInclusion P (foot (o := o) Z) u).range.map (projectedDeckEquiv Z).toMonoidHom

variable [Finite I] [∀ i,Finite (Z i).W]

theorem developed_component_near_orbit (u : AugmentedSlice (o := o) Z P) :
    letI := Cube.developedDeckAction (X := X) o
    ∃ R : ℕ, ∀ v : AugmentedSlice (o := o) Z P,
      Relation.EqvGen (fun x y : AugmentedSlice (o := o) Z P => x ≤ y) u v →
        augmentedOrigin Z v.val ∈ orbitNear (D := metric X o) (augmentedOrigin Z u.val)
          (developedBasedImage Z P u) R := by
  classical
  let _ : MulAction (Deck (X := X) (o := o)) (sites X o) := Cube.developedDeckAction o
  let base := augmentedOrigin Z u.val
  obtain ⟨A,_,represents⟩ := finite_component_orbits P (foot (o := o) Z) u
  let size (v : AugmentedSlice (o := o) Z P) := (metric X o).d (augmentedOrigin Z v.val) base
  refine ⟨A.sup size,?_⟩
  intro v linked
  obtain ⟨w,hw,g,in_group,moved⟩ := represents v (Quot.eqvGen_sound linked).symm
  let h := projectedDeckEquiv Z g
  refine ⟨⟨h,⟨g,in_group,rfl⟩⟩,?_⟩
  have position : (augmentedOrigin Z v.val).val = Cube.word h * (augmentedOrigin Z w.val).val :=
    (congrArg (fun k : AugmentedSlice (o := o) Z P => siteCoordinate Z (o,0) k.val) moved.symm).trans
      (site_coordinate_deck Z g w.val)
  change ArtinWords.dist E (augmentedOrigin Z v.val).val (h • base).val ≤ A.sup size
  rw [Cube.developed_deck_coordinate o h base,position,ArtinHull.translate_dist]
  exact Finset.le_sup (f := size) hw

omit [Fintype L] [Finite V] [Finite I] [∀ i,Finite (Z i).W] in
theorem developed_orbit_in_component (u : AugmentedSlice (o := o) Z P) :
    letI := Cube.developedDeckAction (X := X) o
    ∀ h : developedBasedImage Z P u,
      ∃ v : AugmentedSlice (o := o) Z P,
        Relation.EqvGen (fun x y : AugmentedSlice (o := o) Z P => x ≤ y) u v ∧
          augmentedOrigin Z v.val = h.val • augmentedOrigin Z u.val := by
  let _ : MulAction (Deck (X := X) (o := o)) (sites X o) := Cube.developedDeckAction o
  rintro ⟨h,⟨g,in_group,read⟩⟩
  let v := movedAt P (foot (o := o) Z) g u
  have hit := (fixes_part P (foot (o := o) Z) g u).mpr in_group
  refine ⟨v,Quot.eqvGen_exact hit.symm,?_⟩
  apply Subtype.ext
  change siteCoordinate Z (o,0) (deck (foot (o := o) Z) g u.val) = (h • augmentedOrigin Z u.val).val
  rw [site_coordinate_deck,show projectedDeckEquiv Z g = h from read,Cube.developed_deck_coordinate]
  rfl

end
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage.developed_component_near_orbit
