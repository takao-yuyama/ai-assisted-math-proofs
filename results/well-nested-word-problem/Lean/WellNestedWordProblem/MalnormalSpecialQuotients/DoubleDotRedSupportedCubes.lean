import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotContactConvexity
import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotRedWallEdges

/-! When every vertex of a developed black cube belongs to one
peripheral elevation, the whole cube has an actual red lift. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical CategoryTheory WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.CubicalGeometry.Depth
attribute [local instance] WellNestedWordProblem.Geometry.Electric.Combing.toGroup
noncomputable section

variable {G L V I : Type} [GroupLaw G] [Fintype L] [Finite V]
variable {E : L → L → Prop} {X : Local E V} {o : V}
variable (e : G ≃* loops X o) (P : I → Subgroup G) (Z : I → Peripheral X) (p : PeripheralFrame X o Z)
variable [∀ i,Finite (Z i).W]
local instance instDecidableEqHyperplane_wNMSQTDoubleDotRedSupportedCubes : DecidableEq (Hyperplane X) := Classical.decEq _

omit [Fintype L] in
/-- A lifted black cube in the red support lifts to a red cube
with the prescribed initial Artin coordinate and red label. -/
theorem red_cube_of_supported_corners
    (c : Coset P) (u : Site (Foot (X := X) (o,0)))
    (red : ∀ (s : Finset (Hyperplane X)) (sub : s ⊆ u.face.axes),
      coordinate u * u.face.product s sub ∈ peripheralCoordinates o e P Z p c) :
    ∃ R : RedCube (Z c.label), R.base = u.face ∧ AtPeripheralOrigin e P Z p c R (coordinate u) := by
  let C := u.face
  let Q := Z c.label
  let root := p c.label
  let g := peripheralStart X o e p c
  let internal (s : Finset (Hyperplane X)) (sub : s ⊆ C.axes) : sites Q.Y root :=
    ⟨g⁻¹*(coordinate u*C.product s sub),by
      obtain ⟨x,⟨y,read⟩,loc⟩ := red s sub
      rw [←loc,←read]
      change g⁻¹*(g*y.val) ∈ sites Q.Y root
      rw [inv_mul_cancel_left]
      exact y.property⟩
  let point (s : Finset (Hyperplane X)) := proj Q.Y root (internal (s ∩ C.axes) Finset.inter_subset_right)
  have using_sub (s : Finset (Hyperplane X)) (sub : s ⊆ C.axes) :
      point s = proj Q.Y root (internal s sub) := by
    have trim : s ∩ C.axes = s := Finset.inter_eq_left.mpr sub
    unfold point
    apply congrArg (proj Q.Y root)
    apply Subtype.ext
    change g⁻¹*(coordinate u*C.product (s ∩ C.axes) _) = g⁻¹*(coordinate u*C.product s _)
    exact congrArg (fun z => g⁻¹*(coordinate u*z)) (Finset.noncommProd_congr trim (fun _ _ => rfl) _)
  let R : RedCube Q := by
    refine ⟨C,point,?_,?_,?_⟩
    · intro s
      exact using_sub (s ∩ C.axes) Finset.inter_subset_right
    · intro s
      let z := s ∩ C.axes
      let sub : z ⊆ C.axes := Finset.inter_subset_right
      have route : Path (cover X) (o,0) (coordinate u * C.product z sub) (C.corner z) :=
        (coordinate_path u).append (C.in_cube z sub)
      let physical : sites X o := ⟨coordinate u * C.product z sub,(C.corner z).1,DoubleDot.forget X route⟩
      have proj_eq : proj X o physical = C.point z := proj_of_path X physical (DoubleDot.forget X route)
      have coord : peripheralStart X o e p c * (internal z sub).val = physical.val :=
        mul_inv_cancel_left g _
      exact (peripheral_support_project e P Z p c physical (internal z sub) coord).trans
        (proj_eq.trans (C.support s))
    · intro s sub h ht off
      let sub' : insert h s ⊆ C.axes := Finset.insert_subset_iff.mpr ⟨ht,sub⟩
      rw [using_sub s sub,using_sub (insert h s) sub']
      apply projects_edge Q.Y root (color X h)
      have prod : C.product (insert h s) sub' = C.product s sub * gen E (color X h) :=
        Finset.noncommProd_insert_of_notMem' _ _ _ _ off
      change g⁻¹ * (coordinate u * C.product (insert h s) sub') =
        (g⁻¹ * (coordinate u * C.product s sub)) * gen E (color X h)
      simp only [prod,mul_assoc]
  refine ⟨R,rfl,internal ∅ (Finset.empty_subset _),?_,?_⟩
  · exact (using_sub ∅ (Finset.empty_subset _)).symm
  · change g*(g⁻¹*(coordinate u*C.product ∅ _)) = coordinate u
    rw [mul_inv_cancel_left,Cube.product_empty,mul_one]

end
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube.red_cube_of_supported_corners
