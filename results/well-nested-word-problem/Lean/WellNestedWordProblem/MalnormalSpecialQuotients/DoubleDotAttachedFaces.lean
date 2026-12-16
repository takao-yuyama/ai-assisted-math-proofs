import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotTransverseArrangement
import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotMixedIncidences
import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotAugmentedFlatEdges

/-! A geometric transverse contact produces a genuine mixed face
incidence in the flat part of the augmented binary cut. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical CategoryTheory WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.MalnormalSpecialQuotients.Development
noncomputable section

variable {L V : Type} {E : L → L → Prop} {X : Local E V} [Fintype L] [Finite V]
variable {o : V} {D : Finset (Hyperplane X)} {t : Mask X} {a : Hyperplane X}
local instance instDecidableEqHyperplane_wNMSQTDoubleDotAttachedFaces : DecidableEq (Hyperplane X) := Classical.decEq _

/-- A designated positive cutting edge at a carrier origin has a
lift in the flat black component with that label. -/
theorem wall_site_for_edge (b : EdgeCarrierLabel (D := D) (t := t) o a) {x : sites X o}
    (hx : x ∈ edgeCarrier o a b) {y : Sheets X}
    (e : (cover X).edge (color X a) (proj X o x,CutLocal.sheet X o x) y) (axis : axisOf e = a) :
    ∃ u : WallSite (D := D) (t := t) o a,
      edgeLabel o a u = b ∧ u.val.val.face = line e ∧ coordinate u.val.val = x.val := by
  obtain ⟨_,⟨v,rfl⟩⟩ := b
  have off : a ∉ D := fun h => Finset.disjoint_left.mp v.val.property.1 v.property h
  have walk : Path (cover X) (o,0) x.val ((line e).corner ∅) :=
    (line_start e).symm ▸ CutLocal.lifted X o x
  obtain ⟨w,face,read⟩ := site_for_coordinate (line e) walk
  have retained : a ∈ w.face.axes := by
    rw [face]
    change a ∈ {axisOf e}
    rw [axis]
    exact Finset.mem_singleton_self _
  have avoid : Disjoint w.face.axes D := by
    rw [face]
    change Disjoint {axisOf e} D
    rw [axis]
    exact Finset.disjoint_singleton_left.mpr off
  have phase (i : Hyperplane X) (hi : i ∈ D) : w.face.sheet i = t i :=
    (congrArg (fun C : Cube X => C.sheet i) face).trans
      (CutLocal.in_phase X o (D : Set (Hyperplane X)) t (physicalComponent o v.val) hx.1 i hi)
  let u : WallSite (D := D) (t := t) o a := ⟨⟨w,avoid,phase⟩,retained⟩
  have value : physicalSite o u.val = x := Subtype.ext read
  refine ⟨u,Subtype.ext (Prod.ext (Subtype.ext ?_) ?_),face,read⟩
  · change CutLocal.label X o _ (physicalSite o u.val) = (physicalComponent o v.val).val
    rw [value]
    exact hx.1
  · change (QuotientGroup.mk (coordinate u.val.val) : Index E (color X a)) = _
    exact (congrArg QuotientGroup.mk read).trans hx.2

end
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube

namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical CategoryTheory WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.CubicalGeometry.Depth
attribute [local instance] WellNestedWordProblem.Geometry.Electric.Combing.toGroup
noncomputable section

variable {G L V I : Type} [GroupLaw G] [Fintype L] [Finite V]
variable {E : L → L → Prop} {X : Local E V} {o : V}
variable {D : Finset (Hyperplane X)} {t : Mask X} {a : Hyperplane X}
variable (e : G ≃* loops X o) (P : I → Subgroup G) (Z : I → Peripheral X) (p : PeripheralFrame X o Z)
variable [∀ i,Finite (Z i).W]

local instance instDecidableEqHyperplane_wNMSQTDoubleDotAttachedFaces : DecidableEq (Hyperplane X) := Classical.decEq _

/-- The original face occurs in the flat common part of the binary
cut at the specified parity. -/
def isFlatCommonFace (b : Stage Z ∅ 0) : Prop :=
  ∃ f : AugmentedFlat Z D t {a}, f.val.val.val = b.val

/-- In a flat common part the physical black label and the peripheral
coset have a genuine lifted incidence if they meet transversely. -/
theorem augmented_contact
    (sy : ∀ a b,E a b → E b a) (ir : ∀ a,¬E a a)
    (b : Cube.EdgeCarrierLabel (D := D) (t := t) o a) (c : Coset P)
    (touch : Cube.transverseContact o a e P Z p b c) :
    ∃ u : Cube.WallSite (D := D) (t := t) o a, ∃ R : RedCube (Z c.label),
      ∃ v w : AugmentedSite Z (o,0),
        Cube.edgeLabel o a u = b ∧ v.face = original (t := 0) Z u.val.val.face ∧
        w.face = originalRed Z c.label R ∧
        isFlatCommonFace (D := D) (t := t) (a := a) Z v.face ∧
        isFlatCommonFace (D := D) (t := t) (a := a) Z w.face ∧
        Cube.AtPeripheralOrigin e P Z p c R (siteCoordinate Z (o,0) w) ∧ v ≤ w := by
  obtain ⟨x,hx,R,y,edge,base,axis,red⟩ := Cube.red_cube_from_transverse_contact o a e P Z p b c touch
  obtain ⟨u,lab,face,read⟩ := Cube.wall_site_for_edge b hx edge axis
  obtain ⟨v,w,v_face,w_face,_,w_proj,joined⟩ :=
    mixed_incidence_at Z (o,0) sy ir u.val.val c.label R (face.trans base.symm)
  have v_in : isFlatCommonFace (D := D) (t := t) (a := a) Z v.face := by
    rw [v_face]
    let C := u.val.val.face
    have fit : Cell.allowed Z D t (.inl C) := by
      refine ⟨∅,Finset.empty_subset _,fun j hj => ?_⟩
      change (C.sheet + bits X ∅) j = t j
      rw [bits_empty,add_zero]
      exact u.val.property.2 j hj
    exact ⟨⟨⟨⟨.inl C,fit⟩,Finset.singleton_subset_iff.mpr u.property⟩,u.val.property.1⟩,rfl⟩
  have w_in : isFlatCommonFace (D := D) (t := t) (a := a) Z w.face := by
    rw [w_face]
    exact ⟨⟨⟨⟨.inr ⟨c.label,R⟩,trivial⟩,trivial⟩,trivial⟩,rfl⟩
  have red_at : Cube.AtPeripheralOrigin e P Z p c R (siteCoordinate Z (o,0) w) := by
    change Cube.AtPeripheralOrigin e P Z p c R (Cube.coordinate (blackProjection Z (o,0) w))
    rwa [w_proj,read]
  exact ⟨u,R,v,w,lab,v_face,w_face,v_in,w_in,red_at,joined⟩

end
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage.augmented_contact
