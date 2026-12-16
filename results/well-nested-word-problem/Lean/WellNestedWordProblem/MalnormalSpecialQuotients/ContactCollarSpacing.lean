import WellNestedWordProblem.MalnormalSpecialQuotients.ContactVoltageTransport
import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinCollarSpacing

/-! An invariant finite voltage cover realizes the spacing
radius required by the joined walls on the actual contact chart. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore
open WellNestedWordProblem.MalnormalSpecialQuotients WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall
open WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {A R I : Type} [GroupLaw A] [Group R] [Finite R] {seeds : List (Set A)}
local instance instMulActionOrientedWalls_wNMSQTContactCollarSpacing : MulAction A (OrientedWalls seeds) := orientedWallAction seeds
variable {N : Subgroup A} [N.Normal] [N.FiniteIndex] {disc : Discrete seeds}
local instance instFiniteOrbitSubtypeMemSubgroupOrientedWalls_wNMSQTContactCollarSpacing : Finite (Orbit N (OrientedWalls seeds)) := finitely_many_oriented_wall_orbits N
local notation "Cross" => (finiteCrossingLabels (point N (V:=OrientedWalls seeds)) (oppositeWallOrbit N (seeds:=seeds)))
local notation "Label" => (WallOrbitAlphabet (seeds:=seeds) N)
local instance instFintypeWallOrbitAlphabet_wNMSQTContactCollarSpacing : Fintype Label := Fintype.ofFinite _
variable (K : ContactArtinChart N disc)
local instance instFiniteV_wNMSQTContactCollarSpacing : Finite K.V := K.finite

section
variable (ρ : Artin (finiteCrossingLabels (point N (V:=OrientedWalls seeds))
  (oppositeWallOrbit N (seeds:=seeds))) →* R)
local notation "Y" => (finiteCover K.model (ambientArtinVoltage N disc K.noSwap ρ))

def ContactArtinChart.refinedDevelopment : sites K.model K.origin ≃ sites Y (K.origin,1) :=
  K.chart.symm.trans (K.refinedChart ρ)

theorem ContactArtinChart.refined_development_coordinates (x : sites K.model K.origin) :
    (K.refinedDevelopment ρ x).val=x.val := by
  change (K.refinedChart ρ (K.chart.symm x)).val=x.val
  rw [K.refined_chart_coordinates,K.chart.apply_symm_apply]

end

theorem ContactArtinChart.has_spaced_collars (C : I→Set (sites K.model K.origin))
    (active : (a : Label) → I → Index Cross a → Prop) (δ M : ℕ)
    (hyperbolic : Rips.FourPoint (metric K.model K.origin) δ)
    (inhabited : ∀ i,(C i).Nonempty)
    (convex : ∀ i,Convex (metric K.model K.origin) (C i))
    (overlap : ∀ {i j},i≠j → OverlapBound (metric K.model K.origin) (C i) (C j) (4*δ) M)
    (horizontal : ∀ κ,∃ cut,UniformHorizontalCut C active κ cut) :
    ∃ P : FiniteIndexNormalSubgroup (Artin Cross),
      let ρ := QuotientGroup.mk' P.toSubgroup
      let Y := finiteCover K.model (ambientArtinVoltage N disc K.noSwap ρ)
      Nonempty (SpacedArtinCollars Y (K.origin,1) (fun i=>K.refinedDevelopment ρ '' C i) active K.ir δ M) := by
  obtain ⟨r,choice⟩ := choose_spacing_before_refining_artin_collars K.model K.origin
    C active K.ir δ M hyperbolic inhabited convex overlap horizontal
  obtain ⟨P,wide⟩ := invariant_cover_separates_wall_origins N disc K.model K.origin K.noSwap r
  let ρ := QuotientGroup.mk' P.toSubgroup
  let Y := finiteCover K.model (ambientArtinVoltage N disc K.noSwap ρ)
  exact ⟨P,choice Y (K.origin,1) (K.refinedDevelopment ρ)
    (K.refined_development_coordinates ρ) wide⟩

end
end WellNestedWordProblem.Geometry.Walls.CubicalCenter

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.ContactArtinChart.has_spaced_collars
