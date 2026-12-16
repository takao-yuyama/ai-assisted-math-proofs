import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotTransverseArrangement
import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinConvexSquareIntegration

/-! The origins of all genuine attachments between a fixed black
and red carrier form a convex set, using both sides of the wall. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.MalnormalSpecialQuotients.ArtinHull WellNestedWordProblem.CubicalGeometry.Depth
attribute [local instance] WellNestedWordProblem.Geometry.Electric.Combing.toGroup
noncomputable section

variable {G L V I : Type} [GroupLaw G] [Fintype L] [Finite V]
variable {E : L → L → Prop} {X : Local E V} (o : V)
variable {D : Finset (Hyperplane X)} {t : Mask X} (a : Hyperplane X)
variable (e : G ≃* loops X o) (P : I → Subgroup G) (Z : I → Peripheral X) (p : PeripheralFrame X o Z)

def blackCoordinates (b : EdgeCarrierLabel (D := D) (t := t) o a) : Set (Artin E) :=
  Subtype.val '' edgeCarrier o a b

def peripheralCoordinates (c : Coset P) : Set (Artin E) :=
  Subtype.val '' peripheralSupport X o e P Z p c

/-- Convexity of a black carrier as a subset of the Artin group. -/
theorem black_coordinates_convex (b : EdgeCarrierLabel (D := D) (t := t) o a) :
    Convex (blackCoordinates o a b) := by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ z bt
  let z' : sites X o := ⟨z,metric_convex X o x.property y.property bt⟩
  refine ⟨z',?_,rfl⟩
  exact ⟨CutLocal.block_convex X o _ _ hx.1 hy.1 z' bt,
    CutLocal.link_coset_convex (color X a) b.val.2 _ hx.2 _ hy.2 _ bt⟩

omit [Finite V] in
/-- Convexity of a red elevation as a subset of the Artin group. -/
theorem peripheral_coordinates_convex (c : Coset P) :
    Convex (peripheralCoordinates o e P Z p c) := by
  rintro _ ⟨u,⟨x,hx⟩,rfl⟩ _ ⟨v,⟨y,hy⟩,rfl⟩ z bt
  let g := peripheralStart X o e p c
  let z' : sites X o := ⟨z,metric_convex X o u.property v.property bt⟩
  let w := g⁻¹*z
  have translated : interval E x.val w y.val := by
    change dist E x.val w + dist E w y.val = dist E x.val y.val
    have first : g⁻¹*u.val = x.val := by rw [←hx,inv_mul_cancel_left]
    have last : g⁻¹*v.val = y.val := by rw [←hy,inv_mul_cancel_left]
    rw [←first,←last,show w = g⁻¹*z from rfl,translate_dist,translate_dist,translate_dist]
    exact bt
  refine ⟨z',⟨⟨w,metric_convex (Z c.label).Y (p c.label) x.property y.property translated⟩,?_⟩,rfl⟩
  exact mul_inv_cancel_left g z

/-- A common origin requires the endpoint across the wall to stay
in the same peripheral elevation. -/
def contactOrigins (b : EdgeCarrierLabel (D := D) (t := t) o a) (c : Coset P) : Set (Artin E) :=
  {g | g ∈ blackCoordinates o a b ∧ g ∈ peripheralCoordinates o e P Z p c ∧
    g * gen E (color X a) ∈ peripheralCoordinates o e P Z p c}

theorem contact_origins_convex (b : EdgeCarrierLabel (D := D) (t := t) o a) (c : Coset P) :
    Convex (contactOrigins o a e P Z p b c) := by
  rintro x ⟨xb,xr,xe⟩ y ⟨yb,yr,ye⟩ z bt
  have zb := black_coordinates_convex o a b _ xb _ yb _ bt
  have zr := peripheral_coordinates_convex o e P Z p c _ xr _ yr _ bt
  have position {w : Artin E} (h : w ∈ blackCoordinates o a b) :
      (QuotientGroup.mk w : Index E (color X a)) = b.val.2 := by
    rcases h with ⟨v,hv,rfl⟩
    exact hv.2
  let k := gen E (color X a)
  have parallel : interval E (x*k) (z*k) (y*k) := by
    change dist E (x*k) (z*k) + dist E (z*k) (y*k) = dist E (x*k) (y*k)
    rw [wall_translation_isometric _ ((position xb).trans (position zb).symm),
      wall_translation_isometric _ ((position zb).trans (position yb).symm),
      wall_translation_isometric _ ((position xb).trans (position yb).symm)]
    exact bt
  exact ⟨zb,zr,peripheral_coordinates_convex o e P Z p c _ xe _ ye _ parallel⟩

end
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube.contact_origins_convex
