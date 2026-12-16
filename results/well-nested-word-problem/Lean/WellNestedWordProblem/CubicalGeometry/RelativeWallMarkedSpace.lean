import WellNestedWordProblem.CubicalGeometry.RelativeBankSeeds
import WellNestedWordProblem.CubicalGeometry.RelativeSideDensity
import WellNestedWordProblem.MalnormalSpecialQuotients.ConvexOrbitPullback
import WellNestedWordProblem.MalnormalSpecialQuotients.MarkedEmbeddingTransport
import WellNestedWordProblem.CubicalGeometry.FilledWordMarking

/-! A bank stabilizer has an intrinsic hyperbolic marking.
There is a single quasiconvexity bound for all of its translated
relative seed halfspaces, obtained from the uniform side density. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.MalnormalSpecialQuotients WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex
open scoped Pointwise
attribute [local instance] Electric.Combing.toGroup
set_option maxHeartbeats 3400000
noncomputable section

variable {G : Type} [GroupLaw G] {seeds : List (Set G)}
variable (disc : Discrete seeds) (K : Subgroup G) [K.Normal] (loops : CubicalOrbitLoops seeds disc K)
local notation "Quo" => (G⧸K)
local notation "V" => (FilledOrbitVertex disc K)
local notation "E" => (FilledOrbitGerm disc K)
local notation "D" => (filledMetric disc K loops)
local notation "Bank" => (filledWallBank disc K loops)
local notation "Side" => (filledDirectedSide disc K loops)
local notation "J" => (filledBankGroup disc K loops)
local instance instMulActionQuotientSubgroupFilledOrbitVertex_wNCubeRelativeWallMarkedSpace : MulAction Quo V := filledOrbitGroupAction disc K

variable (L : LocalFamily seeds)
variable (images : ∀ c : Finset (Orientation seeds),Good c→Finite ((stabilizer c).map (QuotientGroup.mk' K)))
variable (geometry : FilledSquareGeometry disc K) (embed : CellsEmbedded seeds K)

include geometry embed L images in
theorem filled_bank_group_hyperbolic_marking (f : E) (o : Bank f) {T : Type} :
    letI : GroupLaw Quo := WNPlane.projectLaw _
    letI : GroupLaw (J f) := WNPlane.projectLaw _
    ∀ {ev : T→Quo} (m : MullerSchupp.CenterGeometry.Marking ev) (C : ℕ),Rips.FourPoint (wordDistance m) C →
      ∃ (U : Type) (ev' : U→J f) (n : MullerSchupp.CenterGeometry.Marking ev') (C' : ℕ),Rips.FourPoint (wordDistance n) C' := by
  let _ : GroupLaw Quo := WNPlane.projectLaw _
  let _ : GroupLaw (J f) := WNPlane.projectLaw _
  intro ev m C hyperbolic
  have iso := filled_metric_action_isometric disc K loops
  have left := MullerSchupp.CenterGeometry.dist_translate m.norm
  obtain ⟨factor,lip⟩ := orbit_lipschitz_of_finite_unit_ball o.val (OrdinaryHyperbolicity.geodesic m)
    iso left (marked_unit_ball_finite m)
  obtain ⟨R,convex⟩ := convex_cocompact_carrier_group_quasiconvex C hyperbolic (filled_metric_geodesic disc K loops)
    (Bank f) (fun _ hx _ hy _ bet=>filled_wall_bank_convex disc K loops geometry embed f hx hy bet)
    o.val o.property (J f) (fun g hg=>filled_bank_group_preserves_bank disc K loops f ⟨g,hg⟩)
    (filled_bank_group_cocompact disc K loops L f) iso left (filled_metric_action_proper disc K loops L images o.val)
    factor lip
  have range : (J f).subtype.range=J f := by ext g; exact ⟨fun ⟨h,eq⟩=>eq ▸ h.property,fun h=>⟨⟨g,h⟩,rfl⟩⟩
  have quasiconvex : SetConvex (wordDistance m) ((J f).subtype.range : Set Quo) R := by rwa [range]
  have transport := marked_geometry_of_quasiconvex_embedding (H:=J f) m C hyperbolic
  unfold IsQuasiconvex at transport
  rw [show @Electric.Combing.toGroup Quo (WNPlane.projectLaw _)=(inferInstance : Group Quo) from Group.ext rfl] at transport
  obtain ⟨U,ev',n,C',hyp,_⟩ := transport (J f).subtype (J f).subtype_injective R quasiconvex
  exact ⟨U,ev',n,C',hyp⟩

include geometry embed L images in
theorem filled_relative_seed_halves_uniformly_quasiconvex (f : E) (o : Bank f) {T : Type} :
    letI : GroupLaw (J f) := WNPlane.projectLaw _
    ∀ {ev : T→J f} (m : MullerSchupp.CenterGeometry.Marking ev) (C : ℕ),Rips.FourPoint (wordDistance m) C →
      ∀ (s : List (Set (J f))), (∀ U∈orbits s,∃ e : E,∀ g : J f,g∈U ↔ g.val • o.val∈Side e) →
      ∃ R : ℕ,∀ U∈orbits s,SetConvex (wordDistance m) U R := by
  let _ : GroupLaw (J f) := WNPlane.projectLaw _
  let _ : MulAction (J f) V := MulAction.compHom V (J f).subtype
  intro ev m C hyperbolic s reads
  obtain ⟨M,dense⟩ := filled_bank_orbit_dense_on_each_nonempty_side disc K loops L images geometry embed f o
  have iso (g : J f) (x y : V) : (D).d (g • x) (g • y)=(D).d x y :=
    filled_metric_action_isometric disc K loops g.val x y
  have left := MullerSchupp.CenterGeometry.dist_translate m.norm
  have proper (r : ℕ) : {g : J f | (D).d o.val (g • o.val)≤r}.Finite :=
    (filled_metric_action_proper disc K loops L images o.val r).preimage Subtype.val_injective.injOn
  obtain ⟨factor,lip⟩ := orbit_lipschitz_of_finite_unit_ball o.val (OrdinaryHyperbolicity.geodesic m)
    iso left (marked_unit_ball_finite m)
  obtain ⟨R,quasiconvex⟩ := convex_orbit_pullback_quasiconvex C hyperbolic (filled_metric_geodesic disc K loops)
    o.val M iso left proper factor lip
  refine ⟨R,fun U hu=>?_⟩
  obtain ⟨e,read⟩ := reads U hu
  by_cases live : ∃ g : J f,g.val • o.val∈Side e
  · have convex : Convex D (Bank f∩Side e) := by
      intro x hx y hy z between
      exact ⟨filled_wall_bank_convex disc K loops geometry embed f hx.1 hy.1 between,
        filled_directed_side_convex disc K loops geometry embed e hx.2 hy.2 between⟩
    apply quasiconvex (Bank f∩Side e) convex U
    · exact fun g hg=>⟨filled_bank_group_moves_site disc K loops g o.property,(read g).mp hg⟩
    · intro v hv
      obtain ⟨g,yes,dist⟩ := dense e live v hv.1 hv.2
      exact ⟨g,(read g).mpr yes,dist⟩
  · intro a first
    exact (live ⟨a.first,(read _).mp first⟩).elim

end
end WellNestedWordProblem.Geometry.Walls.CubicalCenter

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.filled_relative_seed_halves_uniformly_quasiconvex
#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.filled_bank_group_hyperbolic_marking
