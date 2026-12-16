import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinPhysicalWallSpread
import WellNestedWordProblem.CubicalGeometry.AmbientArtinVoltage

/-! A single invariant voltage quotient suffices to separate nearby
elevations. Only the induced map on the link-coset shades is needed. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.MalnormalSpecialQuotients.Development
noncomputable section

variable {L V Q R : Type} {E : L→L→Prop} [Finite V] [Group Q] [Finite Q] [Group R]
variable (X : Local E V) (π : Artin E→*Q)

theorem voltage_projection_coordinates (o : V) (q : Q) (x : sites (finiteCover X π) (o,q)) :
    (proj (finiteCover X π) (o,q) x).2=q*π x.val :=
  (transfer X π (reaches (finiteCover X π) (o,q) x)).2

theorem voltage_projection_original (o : V) (q : Q) (x : sites (finiteCover X π) (o,q)) :
    proj X o ⟨x.val,(sites_finiteCover (X:=X) π o q) ▸ x.property⟩=
      (proj (finiteCover X π) (o,q) x).1 :=
  proj_of_path X _ (transfer X π (reaches (finiteCover X π) (o,q) x)).1

variable (φ : Q→*R)

omit [Finite V] [Finite Q] in
theorem refined_voltage_equal_shades (a : L) {x y v w : V×Q}
    (e : (finiteCover X π).edge a x y) (f : (finiteCover X π).edge a v w)
    (h : wall (finiteCover X π) a e=wall (finiteCover X π) a f) :
    (QuotientGroup.mk (φ x.2) : R⧸(linkGroup E a).map (φ.comp π))=QuotientGroup.mk (φ v.2) := by
  have same := QuotientGroup.eq.mp (equal_shades X π a e f h)
  apply QuotientGroup.eq.mpr
  rw [←map_inv,←map_mul,←Subgroup.map_map]
  exact ⟨_,same,rfl⟩

theorem wall_origins_separate_from_voltage_factor (o : V) (r : ℕ)
    (spread : ∀ (a : L) (x y : Artin E),dist E x y≤r →
      (QuotientGroup.mk (φ (π x)) : R⧸(linkGroup E a).map (φ.comp π))=QuotientGroup.mk (φ (π y)) →
      (QuotientGroup.mk x : Index E a)=QuotientGroup.mk y) :
    WallOriginsSeparate (finiteCover X π) (o,1) r := by
  intro a x y u v e f same near
  apply spread a x.val y.val near
  simpa only [voltage_projection_coordinates,one_mul] using refined_voltage_equal_shades X π φ a e f same

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.MalnormalSpecialQuotients WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {A : Type} [GroupLaw A] {seeds : List (Set A)}
local instance instMulActionOrientedWalls_wNMSQTArtinInheritedWallSpread : MulAction A (OrientedWalls seeds) := orientedWallAction seeds
variable (N : Subgroup A) [N.Normal] [N.FiniteIndex] (disc : Discrete seeds)
local instance instFiniteOrbitSubtypeMemSubgroupOrientedWalls_wNMSQTArtinInheritedWallSpread : Finite (Orbit N (OrientedWalls seeds)) := finitely_many_oriented_wall_orbits N
local notation "Cross" => (finiteCrossingLabels (point N (V:=OrientedWalls seeds)) (oppositeWallOrbit N (seeds:=seeds)))

theorem invariant_cover_separates_wall_origins {V : Type} [Finite V] (X : Local Cross V) (o : V)
    (different : ∀ q : Orbit N (OrientedWalls seeds),oppositeWallOrbit N q≠q) (r : ℕ) :
    ∃ P : FiniteIndexNormalSubgroup (Artin Cross),
      WallOriginsSeparate (finiteCover X (ambientArtinVoltage N disc different (QuotientGroup.mk' P.toSubgroup))) (o,1) r := by
  classical
  let _ : Fintype (WallOrbitAlphabet (seeds:=seeds) N) := Fintype.ofFinite _
  obtain ⟨P,wide⟩ := finite_spread Cross r
  let ρ := QuotientGroup.mk' P.toSubgroup
  let π := ambientArtinVoltage N disc different ρ
  let φ : ((A⧸N)→(Artin Cross⧸P.toSubgroup))→*(Artin Cross⧸P.toSubgroup) :=
    Pi.evalMonoidHom _ (1 : A⧸N)
  have read (w : Artin Cross) : φ (π w)=ρ w := by
    change ρ ((finiteAmbientArtinAction N different disc) 1 w)=ρ w
    rw [map_one]
    rfl
  have factors : φ.comp π=ρ := MonoidHom.ext read
  refine ⟨P,wall_origins_separate_from_voltage_factor X π φ o r (fun a x y near h=>wide a x y near ?_)⟩
  apply QuotientGroup.eq.mpr
  have membership := QuotientGroup.eq.mp h
  rwa [factors,read,read] at membership

end
end WellNestedWordProblem.Geometry.Walls.CubicalCenter

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.invariant_cover_separates_wall_origins
