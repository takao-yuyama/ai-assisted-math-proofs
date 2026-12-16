import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotPhysicalEdgeCarriers
import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinPeripheralSupportsAction
import WellNestedWordProblem.MalnormalSpecialQuotients.CarrierUnionGeometry

/-! The physical black carriers and peripheral elevations in a
double-dot edge chamber give a geometric incidence forest. This
is the carrier arrangement to which the augmented face incidence
must be compared. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.CubicalGeometry.Depth WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {G L V I : Type} [GroupLaw G] [Fintype L] [Finite V] [Fintype I]
variable {E : L → L → Prop} {X : Local E V} (o : V)
variable {D : Finset (Hyperplane X)} {t : Mask X} (a : Hyperplane X)

abbrev EdgeCarrierLabel :=
  Set.range (fun u : WallSite (D := D) (t := t) o a => (physicalComponent o u.val,wallPosition o a u))

def edgeCarrier (u : EdgeCarrierLabel (D := D) (t := t) o a) : Set (sites X o) :=
  CutLocal.wallChamber X o (D : Set (Hyperplane X)) u.val.1.val (color X a) u.val.2

variable (e : G ≃* loops X o) (P : I → Subgroup G) (Z : I → Peripheral X) (p : PeripheralFrame X o Z)
variable (C M : ℕ)
variable (spread : ArtinWall.WallOriginsSeparate X o (2*allowance C 0 M+3*C))
variable (chambers : ∀ (k j : CutLocal.live X o (D : Set (Hyperplane X)) t), k ≠ j →
  ∀ x ∈ CutLocal.block X o (D : Set (Hyperplane X)) k.val,
    ∀ y ∈ CutLocal.block X o (D : Set (Hyperplane X)) j.val, 2*allowance C 0 M+3*C < dist E x.val y.val)
variable (overlap : ∀ r s : Coset P, r ≠ s → OverlapBound (metric X o)
  (peripheralSupport X o e P Z p r) (peripheralSupport X o e P Z p s) (4*C) M)

/-- The actual geometric arrangement associated with the next black
cut and the simultaneous peripheral elevations. -/
def edgeArrangement :
    Arrangement (metric X o) (EdgeCarrierLabel (D := D) (t := t) o a) (Coset P) C 0 M where
  black := edgeCarrier o a
  red := peripheralSupport X o e P Z p
  black_convex k arc hs ht i hi :=
    ⟨arc.v i,CutLocal.wall_chamber_convex X o _ _ _ _ arc hs ht i hi,((metric X o).refl _).le⟩
  red_convex r arc hs ht i hi :=
    ⟨arc.v i,peripheral_support_convex X o e P Z p r arc hs ht i hi,((metric X o).refl _).le⟩
  red_inside := peripheral_support_convex X o e P Z p
  separated := by
    rintro ⟨_,⟨u,rfl⟩⟩ ⟨_,⟨v,rfl⟩⟩ different
    exact wall_carriers_apart o _ spread chambers u v (fun h => different (Subtype.ext h))
  overlaps := by simpa only [Nat.zero_add] using overlap

omit [Fintype I] in
theorem edge_arrangement_geometry (hyp : Rips.FourPoint (metric X o) C) :
    let data := edgeArrangement o a e P Z p C M spread chambers overlap
    (carrierGraph data).IsAcyclic ∧ ∀ u,SetConvex (metric X o) (cluster data u) (25*C) := by
  let data := edgeArrangement o a e P Z p C M spread chambers overlap
  exact ⟨incidence_forest data (geodesic X o) hyp,fun u => by
    simpa only [Nat.zero_add] using cluster_quasiconvex data (geodesic X o) hyp u⟩

end
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube.edge_arrangement_geometry
