import WellNestedWordProblem.CubicalGeometry.BalancedBoundaryReferences
import WellNestedWordProblem.CubicalGeometry.FilledBoundaryReferenceAction
import WellNestedWordProblem.CubicalGeometry.FilledBoundaryOrbitBanks
import WellNestedWordProblem.CubicalGeometry.FilledChamberGroups
import WellNestedWordProblem.CubicalGeometry.CompatibleOrbitBoundaryCovers
import WellNestedWordProblem.CubicalGeometry.BoundaryStabilizerFamily
import WellNestedWordProblem.CubicalGeometry.MarkedChamberBoundaryCovers
import WellNestedWordProblem.CubicalGeometry.RegularChamberRefinement

/-! The geometric boundary groups provide the hypotheses of
the synchronized regular cover theorem in each actual chamber. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.CubicalGeometry.SquarePaths WellNestedWordProblem.CubicalGeometry.WallColoring WellNestedWordProblem.CubicalGeometry.Gluing
open WellNestedWordProblem.MalnormalSpecialQuotients WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.CubicalGeometry.Depth
open scoped Pointwise
attribute [local instance] Electric.Combing.toGroup
set_option maxHeartbeats 2500000
noncomputable section

variable {G U Z : Type} [GroupLaw G] {seeds : List (Set G)}
variable (disc : Discrete seeds) (K : Subgroup G) [K.Normal] (loops : CubicalOrbitLoops seeds disc K)

local notation "Q" => (G⧸K)
local notation "V" => (FilledOrbitVertex disc K)
local notation "E" => (FilledOrbitGerm disc K)
local notation "W" => (FilledWall disc K loops)
local notation "Src" => (filledGermSource disc K)
local notation "Wall" => (filledWallOfGerm disc K loops)
local instance instMulActionQuotientSubgroupFilledOrbitVertex_wNCubeActualBoundaryCovers : MulAction Q V := filledOrbitGroupAction disc K
local instance instMulActionQuotientSubgroupFilledOrbitGerm_wNCubeActualBoundaryCovers : MulAction Q E := filledGermGroupAction disc K
local instance instMulActionQuotientSubgroupFilledWall_wNCubeActualBoundaryCovers : MulAction Q W := filledWallAction disc K loops

omit [K.Normal] in
def filledBoundaryRegion {B : Graded V} (P : PartialChamberSheets B U)
    (label : W→Z) {n : ℕ} (paint : (V×U)→Z→Fin n) (j : Fin n)
    (b : FilledColorBoundary disc K loops P label paint j) : SheetRegions P.liftedEdge :=
  ⟨b.val.1,⟨b.property.choose.val.2,congrArg Prod.fst b.property.choose_spec⟩⟩

theorem filled_sheet_region_stabilizer {B : Graded V} (P : PartialChamberSheets B U)
    (label : W→Z) {n : ℕ} (paint : (V×U)→Z→Fin n)
    (D : FilledPanelDynamics disc K loops P label paint) :
    letI := filledPanelSiteAction disc K loops P label paint D
    letI := sheetRegionAction P.liftedEdge (fun g {_ _}=>D.preserves g)
    ∀ c : SheetRegions P.liftedEdge,MulAction.stabilizer Q c=MulAction.stabilizer Q c.val := by
  let _ := filledPanelSiteAction disc K loops P label paint D
  let _ := sheetRegionAction P.liftedEdge (fun g {_ _}=>D.preserves g)
  intro c
  ext g
  change g • c=c ↔ g • c.val=c.val
  exact ⟨congrArg (fun z : SheetRegions P.liftedEdge=>z.val),fun h=>Subtype.ext h⟩

theorem filled_boundary_covers_agree [Finite U] [MulAction Q Z] {B : Graded V} {k : ℕ}
    (P : PartialChamberSheets B U) (label : W→Z) (N : Z→Finset Z)
    (paint : (V×U)→Z→Fin (k+1)) (j : Fin (k+1))
    (S : FilledColorCut disc K loops P label N k paint j)
    (D : FilledPanelDynamics disc K loops P label paint)
    (labels : ∀ (g : Q) w,label (g • w)=g • label w)
    (moves : ∀ (g : Q) a b,b∈N a ↔ g • b∈N (g • a))
    (colours : ∀ (g : Q) (x : V×U) (e : E),Src e=x.1 →
      Same N (k+1) (paint (g • x.1,D.perm g x.1 x.2)) (fun z=>paint x (g⁻¹ • z)) (label (Wall (g • e))))
    (L : LocalFamily seeds)
    (images : ∀ c : Finset (Orientation seeds),Good c →
      Finite ((stabilizer c).map (QuotientGroup.mk' K)))
    (δ : ℕ) (hyperbolic : Rips.FourPoint (filledMetric disc K loops) δ) (radius : S.radius=4*δ)
    (fill : SpecialModelFilling) {T : Type} :
    letI := WNPlane.projectLaw Q
    letI := filledPanelSiteAction disc K loops P label paint D
    letI := sheetRegionAction P.liftedEdge (fun g {_ _}=>D.preserves g)
    letI := filledColorBoundaryAction disc K loops P label paint j D
    letI := filledGermTypeAction disc K loops label N (k+1) (k+1) labels moves
    ∀ {ev : T→Q} (m : MullerSchupp.CenterGeometry.Marking ev) (Δ : ℕ),Rips.FourPoint (wordDistance m) Δ →
      (∀ c : SheetRegions P.liftedEdge,VirtualFiniteSpecialModel (MulAction.stabilizer Q c)) →
    ∃ (J : ∀ c : Orbit Q (SheetRegions P.liftedEdge),FiniteIndexNormalSubgroup (MulAction.stabilizer Q c.out))
      (M : ∀ R : Orbit Q (Set (CubicalGeometry.WallColoring.ColoredGerm (filledGermColorLabel disc K loops label) N (k+1) (k+1))),
        FiniteIndexNormalSubgroup (MulAction.stabilizer Q R.out)),
      ∀ b,ambientCoverKernel Q J (filledBoundaryRegion disc K loops P label paint j b)⊓
        MulAction.stabilizer Q b=ambientCoverKernel Q M (filledBoundaryReference disc K loops P label N k paint j b) := by
  classical
  let _ := WNPlane.projectLaw Q
  let _ := filledPanelSiteAction disc K loops P label paint D
  let _ := sheetRegionAction P.liftedEdge (fun g {_ _}=>D.preserves g)
  let _ := filledColorBoundaryAction disc K loops P label paint j D
  let _ := filledGermTypeAction disc K loops label N (k+1) (k+1) labels moves
  intro ev m Δ hyp special
  let X := FilledColorBoundary disc K loops P label paint j
  let chamber := filledBoundaryRegion disc K loops P label paint j
  let ref := filledBoundaryReference disc K loops P label N k paint j
  have chamberMoves (g : Q) (b : X) : chamber (g • b)=g • chamber b := Subtype.ext rfl
  have refMoves := filled_boundary_reference_moves disc K loops P label N k paint j D S.geometry S.embed
    S.radius S.near (fun {_ _}=>S.higher) (fun {_ _}=>S.matched) labels moves colours
  have bank := sheet_site_orbit_bank D.perm D.one D.mul (filled_vertices_have_finite_orbit_bank disc K L)
  have finite := sheet_region_orbits_finite P.liftedEdge (fun g {_ _}=>D.preserves g) bank
  refine compatible_boundary_cover_kernels chamber ref chamberMoves refMoves finite (fun x=>?_) (fun c=>?_)
  · let p := x.property.choose
    have belongs := (filled_panel_reference_contains_germ disc K loops P label N paint j p).1
    exact filled_reference_has_finite_boundary_fiber disc K loops P label N k paint j
      (show (ref x).Nonempty from ⟨_,belongs⟩)
  · let A := MulAction.stabilizer Q c.out
    have same := filled_sheet_region_stabilizer disc K loops P label paint D c.out
    have family : HasOrbitBank A {b : X | chamber b=c.out} := by
      have eq : {b : X | chamber b=c.out}={b : X | b.val.1=c.out.val} :=
        Set.ext (fun b=>by
          change chamber b=c.out ↔ b.val.1=c.out.val
          exact ⟨congrArg (fun z : SheetRegions P.liftedEdge=>z.val),fun h=>Subtype.ext h⟩)
      change HasOrbitBank (MulAction.stabilizer Q c.out) _
      rw [eq,same]
      exact filled_color_boundary_family_has_orbit_bank disc K loops P label paint j D L c.out.val
    have near : ∀ a b,(filledWallProximity disc K loops (4*δ)).Adj a b → label b∈N (label a) := by
      simpa only [radius] using S.near
    have joint {a b : X} (left : chamber a=c.out) (right : chamber b=c.out) (different : a≠b) :
        Finite (MulAction.stabilizer Q a⊓MulAction.stabilizer Q b : Subgroup Q) :=
      filled_color_distinct_component_groups_finite disc K loops P label paint j D S.geometry S.embed L images
        δ k hyperbolic N near S.proper (fun {_ _}=>S.higher) (fun {_ _}=>S.matched) a b
        (congrArg (fun z : SheetRegions P.liftedEdge=>z.val) (left.trans right.symm)) different
    obtain ⟨I,finI,rep,atCh,represents,almost⟩ :=
      orbit_representative_stabilizers_almost_malnormal chamber chamberMoves c.out family
        (fun {_ _}=>joint)
    let _ : Finite I := finI
    let _ := Fintype.ofFinite I
    refine ⟨I,finI,rep,atCh,represents,?_⟩
    let H (i : I) := (MulAction.stabilizer Q (rep i)).subgroupOf A
    let p := c.out.property.choose
    obtain ⟨r,convex⟩ :=
      filled_chamber_group_quasiconvex disc K loops P D.perm D.one D.mul (fun g {_ _}=>D.preserves g)
        L p S.geometry S.embed S.edges images m Δ hyp
    have chamberQC : SetConvex (wordDistance m) (A : Set Q) r := by
      change SetConvex (wordDistance m) (MulAction.stabilizer Q c.out : Set Q) r
      rw [same,←c.out.property.choose_spec]
      exact convex
    have boundaryQC (i : I) : ∃ R,SetConvex (wordDistance m) ((H i).map A.subtype : Set Q) R := by
      have equal : (H i).map A.subtype=MulAction.stabilizer Q (rep i) := by
        ext g
        constructor
        · rintro ⟨a,fixed,rfl⟩
          exact fixed
        · intro fix
          have stays : g∈A := by
            change g∈MulAction.stabilizer Q c.out
            rw [←atCh i]
            exact equivariant_stabilizer_le chamber chamberMoves (rep i) fix
          exact ⟨⟨g,stays⟩,fix,rfl⟩
      rw [equal]
      exact filled_color_boundary_group_quasiconvex disc K loops P label N k paint j D S.geometry S.embed L
        S.radius S.near (fun {_ _}=>S.higher) (fun {_ _}=>S.matched) images (rep i) m Δ hyp
    have covers := @deep_covers_for_marked_chamber Q T I (WNPlane.projectLaw Q) inferInstance ev
    unfold IsQuasiconvex at covers
    rw [show @Electric.Combing.toGroup Q (WNPlane.projectLaw Q)=(inferInstance : Group Q) from Group.ext rfl]
      at covers
    exact covers fill m Δ hyp A r chamberQC (special c.out) H boundaryQC almost

end
end WellNestedWordProblem.Geometry.Walls.CubicalCenter

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.filled_boundary_covers_agree
