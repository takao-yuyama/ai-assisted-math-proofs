import WellNestedWordProblem.CubicalGeometry.FilledBoundaryGroupIntersections
import WellNestedWordProblem.CubicalGeometry.FilledChamberGroups
import WellNestedWordProblem.MalnormalSpecialQuotients.VirtualModelSubgroups

/-! The panel orbit bank restricts to a finite bank on each
developed boundary. The resulting stabilizer is quasiconvex
and inherits the virtual special model of its chamber group. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.CubicalGeometry.SquarePaths WellNestedWordProblem.CubicalGeometry.WallColoring WellNestedWordProblem.MalnormalSpecialQuotients WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore Relation
open scoped Pointwise
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {G U Z : Type} [GroupLaw G] {seeds : List (Set G)}
variable (disc : Discrete seeds) (K : Subgroup G) [K.Normal] (loops : CubicalOrbitLoops seeds disc K)

local notation "Q" => (G⧸K)
local notation "V" => (FilledOrbitVertex disc K)
local notation "E" => (FilledOrbitGerm disc K)
local notation "W" => (FilledWall disc K loops)
local notation "Wall" => (filledWallOfGerm disc K loops)
local notation "Src" => (filledGermSource disc K)
local notation "Dst" => (filledGermTarget disc K)
local notation "Side" => (filledDirectedSide disc K loops)
local notation "Bank" => (filledWallBank disc K loops)
local notation "Oriented" => (orientedWallOfFilledGerm disc K loops)
local instance instMulActionQuotientSubgroupFilledOrbitVertex_wNCubeFilledBoundaryOrbitBanks : MulAction Q V := filledOrbitGroupAction disc K

theorem filled_color_boundary_support_has_orbit_bank [Finite U] {B : Graded V}
    (P : PartialChamberSheets B U) (label : W→Z) (N : Z→Finset Z) (k : ℕ)
    (paint : (V×U)→Z→Fin (k+1)) (j : Fin (k+1))
    (D : FilledPanelDynamics disc K loops P label paint)
    (geometry : FilledSquareGeometry disc K) (embed : CellsEmbedded seeds K) (L : LocalFamily seeds)
    (r : ℕ) (near : ∀ e f,(filledWallProximity disc K loops r).Adj e f → label f∈N (label e))
    (higher : ∀ {x y},P.liftedEdge x y → ∀ e : E,Src e=x.1 → Dst e=y.1 →
      j<paint x (label (Wall e)))
    (matched : ∀ {x y},P.liftedEdge x y → ∀ e : E,Src e=x.1 → Dst e=y.1 →
      Same N (k+1) (paint x) (paint y) (label (Wall e)))
    (b : FilledColorBoundary disc K loops P label paint j) :
    letI := filledColorBoundaryAction disc K loops P label paint j D
    HasOrbitBank (MulAction.stabilizer Q b) (filledColorBoundarySupport disc K loops P label paint j b) := by
  let _ := filledColorBoundaryAction disc K loops P label paint j D
  let _ := filledColorPanelAction disc K loops P label paint j D
  let Panel := FilledColorPanel disc K loops P label paint j
  let key := colorBoundaryOfPanel disc K loops P label paint j
  let support := filledColorBoundarySupport disc K loops P label paint j
  let f (p : Panel) := p.val.2.1
  have equiv (g : Q) (p : Panel) : key (g • p)=g • key p :=
    Subtype.ext (filled_color_panel_key_moves disc K loops P label paint j D g p)
  have fibre := MalnormalSpecialQuotients.equivariant_fiber_orbit_bank
    (filled_color_panels_have_orbit_bank disc K loops P label paint j D L) key equiv b
  have bank := equivariant_image_orbit_bank fibre f (fun _ _=>rfl)
  suffices actual : f '' {p | key p=b}=support b by
    change HasOrbitBank (MulAction.stabilizer Q b) (support b)
    rw [←actual]
    exact bank
  obtain ⟨p,read⟩ := b.property
  obtain rfl : key p=b := Subtype.ext read
  ext x
  change x∈f '' {q | key q=key p} ↔
    x∈filledColorBoundarySupport disc K loops P label paint j (colorBoundaryOfPanel disc K loops P label paint j p)
  rw [filled_color_boundary_support_eq disc K loops P label paint j geometry embed D.edgeGraph p]
  constructor
  · rintro ⟨q,align,rfl⟩
    have chamber : (key q).val.1=(key p).val.1 := congrArg (fun z=>z.val.1) align
    have side : Side q.val.1=Side p.val.1 := congrArg (fun z=>z.val.2.val) align
    have memQ : q.val.2∈(key q).val.1 := ReflTransGen.refl
    have memP : q.val.2∈(key p).val.1 := chamber ▸ memQ
    have path : ReflTransGen P.liftedEdge p.val.2 q.val.2 := memP
    exact ⟨q.val.2.2,by simpa only [f,Prod.mk.eta] using path,
      ⟨q.val.1,q.property.1,side,q.property.2.1⟩⟩
  · rintro ⟨s,reached,missing⟩
    obtain ⟨e,atSrc,side,blocked⟩ := missing
    have atPanel := filled_color_panel_missing disc K loops P label paint j p
    have atX : filledBankCrossingMissing disc K loops P p.val.1 (x,s) := ⟨e,atSrc,side,blocked⟩
    have known := filled_boundary_label_type_preserved disc K loops geometry embed P D.edgeGraph r k label N
      near paint j (fun {_ _}=>higher) (fun {_ _}=>matched) reached atPanel atX p.property.2.2
    have wall : Wall e=Wall p.val.1 := Quotient.sound (Or.inl (Subtype.ext side))
    have color : paint (x,s) (label (Wall e))=j := by
      rw [wall]
      exact (known.color N).symm.trans p.property.2.2
    let q : Panel := ⟨(e,(x,s)),atSrc,blocked,color⟩
    have eqRegion : reachedSites P.liftedEdge p.val.2=reachedSites P.liftedEdge (x,s) :=
      reached_sites_eq_of_reach P.liftedEdge (fun {_ _}=>P.lifted_edge_symm) reached
    exact ⟨q,Subtype.ext (Prod.ext eqRegion.symm (Subtype.ext side)),rfl⟩

theorem filled_color_boundary_group_quasiconvex [Finite U] {B : Graded V}
    (P : PartialChamberSheets B U) (label : W→Z) (N : Z→Finset Z) (k : ℕ)
    (paint : (V×U)→Z→Fin (k+1)) (j : Fin (k+1))
    (D : FilledPanelDynamics disc K loops P label paint)
    (geometry : FilledSquareGeometry disc K) (embed : CellsEmbedded seeds K) (L : LocalFamily seeds)
    (r : ℕ) (near : ∀ e f,(filledWallProximity disc K loops r).Adj e f → label f∈N (label e))
    (higher : ∀ {x y},P.liftedEdge x y → ∀ e : E,Src e=x.1 → Dst e=y.1 → j<paint x (label (Wall e)))
    (matched : ∀ {x y},P.liftedEdge x y → ∀ e : E,Src e=x.1 → Dst e=y.1 →
      Same N (k+1) (paint x) (paint y) (label (Wall e)))
    (images : ∀ c : Finset (Orientation seeds),Good c → Finite ((stabilizer c).map (QuotientGroup.mk' K)))
    (b : FilledColorBoundary disc K loops P label paint j) {T : Type} :
    letI := WNPlane.projectLaw Q
    letI := filledColorBoundaryAction disc K loops P label paint j D
    ∀ {ev : T→Q} (m : MullerSchupp.CenterGeometry.Marking ev) (δ : ℕ),Rips.FourPoint (wordDistance m) δ →
      ∃ R,WellNestedWordProblem.Geometry.Quasiconvex.SetConvex (wordDistance m) (MulAction.stabilizer Q b : Set Q) R := by
  let _ : GroupLaw Q := WNPlane.projectLaw Q
  let _ := filledColorBoundaryAction disc K loops P label paint j D
  intro ev m δ hyp
  let A := filledColorBoundarySupport disc K loops P label paint j b
  obtain ⟨p,read⟩ := b.property
  have atB : colorBoundaryOfPanel disc K loops P label paint j p=b := Subtype.ext read
  have start := filled_color_panel_missing disc K loops P label paint j p
  have readA := filled_color_boundary_support_eq disc K loops P label paint j geometry embed D.edgeGraph p
  have convex : GateBridge.Convex (filledMetric disc K loops) A := by
    change GateBridge.Convex (filledMetric disc K loops) (filledColorBoundarySupport disc K loops P label paint j b)
    rw [←atB,readA]
    exact filled_boundary_bank_convex disc K loops P geometry embed D.edgeGraph p.val.1 p.val.2 start
  have anchor : p.val.2.1∈A := by
    change p.val.2.1∈filledColorBoundarySupport disc K loops P label paint j b
    rw [←atB,readA]
    exact ⟨p.val.2.2,by rw [Prod.mk.eta],by simpa only [Prod.mk.eta] using start⟩
  let S := MulAction.stabilizer Q b
  obtain ⟨M,lip⟩ := orbit_lipschitz_of_finite_unit_ball p.val.2.1 (OrdinaryHyperbolicity.geodesic m)
    (filled_metric_action_isometric disc K loops) (MullerSchupp.CenterGeometry.dist_translate m.norm) (marked_unit_ball_finite m)
  exact convex_cocompact_carrier_group_quasiconvex δ hyp (filled_metric_geodesic disc K loops)
    A convex p.val.2.1 anchor S
    (fun g hg=>filled_color_boundary_fix_preserves_support disc K loops P label paint j D b g hg)
    (filled_color_boundary_support_has_orbit_bank disc K loops P label N k paint j D geometry embed L
      r near (fun {_ _}=>higher) (fun {_ _}=>matched) b)
    (filled_metric_action_isometric disc K loops) (MullerSchupp.CenterGeometry.dist_translate m.norm)
    (filled_metric_action_proper disc K loops L images p.val.2.1) M lip

end
end WellNestedWordProblem.Geometry.Walls.CubicalCenter

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.filled_color_boundary_support_has_orbit_bank

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.filled_color_boundary_group_quasiconvex
