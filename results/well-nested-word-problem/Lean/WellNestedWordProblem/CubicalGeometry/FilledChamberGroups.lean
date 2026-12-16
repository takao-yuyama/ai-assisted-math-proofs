import WellNestedWordProblem.CubicalGeometry.SheetComponentOrbits
import WellNestedWordProblem.CubicalGeometry.ConvexPartialComponents
import WellNestedWordProblem.CubicalGeometry.FilledWallProximity
import WellNestedWordProblem.CubicalGeometry.FilledWordMarking
import WellNestedWordProblem.MalnormalSpecialQuotients.MarkedEmbeddingTransport

/-! The group of a developed partial chamber has a finite orbit
bank in its convex image. Its intrinsic marked geometry inherits
quasiconvexity from the ambient filled group. -/
namespace WellNestedWordProblem.CubicalGeometry.SquarePaths

def developedChamber {V U : Type} {B : Graded V} (P : PartialChamberSheets B U) (p : V×U) : Set V :=
  Prod.fst '' reachedSites P.liftedEdge p

end WellNestedWordProblem.CubicalGeometry.SquarePaths

namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.CubicalGeometry.SquarePaths WellNestedWordProblem.MalnormalSpecialQuotients WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex Relation
open scoped Pointwise
attribute [local instance] Electric.Combing.toGroup
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
noncomputable section

variable {G U : Type} [GroupLaw G] {seeds : List (Set G)}
variable (disc : Discrete seeds) (K : Subgroup G) [K.Normal] (loops : CubicalOrbitLoops seeds disc K)

local notation "Q" => (G⧸K)
local notation "V" => (FilledOrbitVertex disc K)
local instance instMulActionQuotientSubgroupFilledOrbitVertex_wNCubeFilledChamberGroups : MulAction Q V := filledOrbitGroupAction disc K

omit [K.Normal] in
theorem filled_developed_chamber_convex {B : Graded V} (P : PartialChamberSheets B U)
    (geometry : FilledSquareGeometry disc K) (embed : CellsEmbedded seeds K)
    (edges : B.edge=(filledOrbitGraph disc K loops).Adj) (p : V×U) :
    GateBridge.Convex (filledMetric disc K loops) (developedChamber P p) := by
  have eq : developedChamber P p =
      {x : V | ∃ t : U,ReflTransGen P.liftedEdge p (x,t)} := by
    ext x
    constructor
    · rintro ⟨⟨z,t⟩,path,rfl⟩
      exact ⟨t,path⟩
    · rintro ⟨t,path⟩
      exact ⟨(x,t),path,rfl⟩
  rw [eq]
  exact filled_partial_chamber_components_convex disc K loops geometry embed P edges p

theorem filled_chamber_group_has_orbit_bank [Finite U] {B : Graded V} (P : PartialChamberSheets B U)
    (ρ : Q→V→Equiv.Perm U) (one : ∀ v,ρ 1 v=1)
    (product : ∀ (g h : Q) (v : V),ρ (g*h) v=ρ g (h • v)*ρ h v)
    (preserves : ∀ (g : Q) {x y : V×U},P.liftedEdge x y →
      P.liftedEdge (g • x.1,ρ g x.1 x.2) (g • y.1,ρ g y.1 y.2))
    (L : LocalFamily seeds) (p : V×U) :
    letI := sheetSiteAction ρ one product
    HasOrbitBank (MulAction.stabilizer Q (reachedSites P.liftedEdge p))
      (developedChamber P p) := by
  let _ := sheetSiteAction ρ one product
  have cocompact := sheet_site_orbit_bank ρ one product (filled_vertices_have_finite_orbit_bank disc K L)
  have local_ := reached_sites_has_stabilizer_orbit_bank P.liftedEdge cocompact
    (fun g {_ _}=>preserves g) (fun {_ _}=>P.lifted_edge_symm) p
  exact equivariant_image_orbit_bank local_ Prod.fst (fun _ _=>rfl)

theorem filled_chamber_group_quasiconvex [Finite U] {B : Graded V} (P : PartialChamberSheets B U)
    (ρ : Q→V→Equiv.Perm U) (one : ∀ v,ρ 1 v=1)
    (product : ∀ (g h : Q) (v : V),ρ (g*h) v=ρ g (h • v)*ρ h v)
    (preserves : ∀ (g : Q) {x y : V×U},P.liftedEdge x y →
      P.liftedEdge (g • x.1,ρ g x.1 x.2) (g • y.1,ρ g y.1 y.2))
    (L : LocalFamily seeds) (p : V×U)
    (geometry : FilledSquareGeometry disc K) (embed : CellsEmbedded seeds K)
    (edges : B.edge=(filledOrbitGraph disc K loops).Adj)
    (images : ∀ c : Finset (Orientation seeds),Good c → Finite ((stabilizer c).map (QuotientGroup.mk' K)))
    {T : Type} :
    letI := WNPlane.projectLaw Q
    letI := sheetSiteAction ρ one product
    ∀ {ev : T→Q} (m : MullerSchupp.CenterGeometry.Marking ev) (δ : ℕ),Rips.FourPoint (wordDistance m) δ →
      ∃ R,SetConvex (wordDistance m)
        (MulAction.stabilizer Q (reachedSites P.liftedEdge p) : Set Q) R := by
  let _ : GroupLaw Q := WNPlane.projectLaw Q
  let _ := sheetSiteAction ρ one product
  intro ev m δ hyp
  let C := reachedSites P.liftedEdge p
  let A := developedChamber P p
  let S := MulAction.stabilizer Q C
  have fixed (g : Q) (known : g∈S) : g • A=A := by
    have fix : g • C=C := known
    apply Set.Subset.antisymm
    · rintro _ ⟨_,⟨x,inside,rfl⟩,rfl⟩
      have knownIn : x∈C := inside
      have moved : g • x∈C := fix ▸ Set.smul_mem_smul_set knownIn
      exact ⟨g • x,moved,rfl⟩
    · rintro _ ⟨x,inside,rfl⟩
      have moved : g⁻¹ • x∈C := (S.inv_mem known : g⁻¹ • C=C) ▸ Set.smul_mem_smul_set inside
      exact ⟨g⁻¹ • x.1,⟨g⁻¹ • x,moved,rfl⟩,smul_inv_smul g x.1⟩
  obtain ⟨M,lip⟩ := orbit_lipschitz_of_finite_unit_ball p.1 (OrdinaryHyperbolicity.geodesic m)
    (filled_metric_action_isometric disc K loops) (MullerSchupp.CenterGeometry.dist_translate m.norm) (marked_unit_ball_finite m)
  exact convex_cocompact_carrier_group_quasiconvex δ hyp (filled_metric_geodesic disc K loops) A
    (filled_developed_chamber_convex disc K loops P geometry embed edges p) p.1
    ⟨p,ReflTransGen.refl,rfl⟩ S fixed
    (filled_chamber_group_has_orbit_bank disc K P ρ one product (fun g {_ _}=>preserves g) L p)
    (filled_metric_action_isometric disc K loops) (MullerSchupp.CenterGeometry.dist_translate m.norm)
    (filled_metric_action_proper disc K loops L images p.1) M lip

end
end WellNestedWordProblem.Geometry.Walls.CubicalCenter

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.filled_chamber_group_quasiconvex
