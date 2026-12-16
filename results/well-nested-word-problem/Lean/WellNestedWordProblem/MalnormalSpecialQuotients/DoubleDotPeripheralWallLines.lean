import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotPhysicalEdgeCarriers
import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWallGeodesics
import WellNestedWordProblem.MalnormalSpecialQuotients.SuperconvexNeighborhood

/-! A line in a black wall carrier lies on the positive side of the
cutting direction. If that line belongs to a superconvex peripheral
support, its whole parallel line on the other side also belongs to
the support. Thus a line of contact supplies transverse edges. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.MalnormalSpecialQuotients.Superconvex
noncomputable section

variable {L V : Type} {E : L → L → Prop} {X : Local E V}
variable {o : V} {D : Finset (Hyperplane X)} {t : Mask X} {a : Hyperplane X}
variable [Finite L] [Finite V]

/-- Moving a wall origin one unit across its distinguished edge
stays within the developed special complex. -/
def oppositeVertex (u : WallSite (D := D) (t := t) o a)
    (x : sites X o) (hx : x ∈ wallCarrier o u) : sites X o :=
  ⟨x.val*gen E (color X a), by
    obtain ⟨y,e,_⟩ := edge_of_wall_position o u x hx.2
    exact ⟨y,(reaches X o x).plus _ e⟩⟩

omit [Finite L] [Finite V] in
theorem wall_translation_isometric (b : L) {x y : Artin E}
    (same : (QuotientGroup.mk x : Index E b) = QuotientGroup.mk y) :
    dist E (x*gen E b) (y*gen E b) = dist E x y := by
  have comm := ArtinWall.central E b (QuotientGroup.eq.mp same)
  change size E ((x*gen E b)⁻¹*(y*gen E b)) = size E (x⁻¹*y)
  congr 1
  calc
    (x*gen E b)⁻¹*(y*gen E b) = (gen E b)⁻¹*((x⁻¹*y)*gen E b) := by group
    _ = x⁻¹*y := by rw [←comm.eq,inv_mul_cancel_left]

/-- The transverse translates of a geodesic line in a black carrier
form an actual line in the development. -/
def oppositeLine (u : WallSite (D := D) (t := t) o a) (p : Line (metric X o))
    (inside : ∀ i, p.atIndex i ∈ wallCarrier o u) : Line (metric X o) where
  atIndex i := oppositeVertex u _ (inside i)
  isometric i j ord := by
    change dist E ((p.atIndex i).val*gen E (color X a)) ((p.atIndex j).val*gen E (color X a)) = _
    rw [wall_translation_isometric _ ((inside i).2.trans (inside j).2.symm)]
    exact p.isometric _ _ ord

/-- Superconvexity forces both vertices of each transverse edge
along a line in the intersection to belong to the peripheral set. -/
theorem opposite_line_in (u : WallSite (D := D) (t := t) o a) (p : Line (metric X o))
    (inside : ∀ i, p.atIndex i ∈ wallCarrier o u)
    (Y : Set (sites X o)) (super_ : ContainsLines (metric X o) Y)
    (in_red : ∀ i, p.atIndex i ∈ Y) :
    ∀ i, (oppositeLine u p inside).atIndex i ∈ Y := by
  apply super_
  refine ⟨1, fun i => ⟨p.atIndex i,in_red i,?_⟩⟩
  change size E (((p.atIndex i).val*gen E (color X a))⁻¹*(p.atIndex i).val) ≤ 1
  rw [mul_inv_rev,mul_assoc,inv_mul_cancel,mul_one,size_inv]
  simpa only [eval,letter,SquarePaths.signed,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,List.length_singleton,mul_one,ite_true] using
    size_le E [(color X a,true)]

end
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube.opposite_line_in
