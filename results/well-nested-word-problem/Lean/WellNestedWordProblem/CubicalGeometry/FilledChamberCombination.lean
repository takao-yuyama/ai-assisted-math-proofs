import WellNestedWordProblem.CubicalGeometry.FilledSeamTreeGroups
import WellNestedWordProblem.CubicalGeometry.FilledBoundaryOrbitBanks
import WellNestedWordProblem.MalnormalSpecialQuotients.UseFilledHierarchy

/-! The actual gluing tree meets the hypotheses of the
almost malnormal tree combination theorem. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.CubicalGeometry.SquarePaths WellNestedWordProblem.CubicalGeometry.WallColoring WellNestedWordProblem.MalnormalSpecialQuotients WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling WellNestedWordProblem.Geometry.Quasiconvex
open scoped Pointwise
attribute [local instance] Electric.Combing.toGroup
set_option maxHeartbeats 4200000
noncomputable section

variable {G U Z : Type} [GroupLaw G] {seeds : List (Set G)}
variable (disc : Discrete seeds) (K : Subgroup G) [K.Normal] (loops : CubicalOrbitLoops seeds disc K)

local notation "Quo" => (G⧸K)
local notation "V" => (FilledOrbitVertex disc K)
local notation "W" => (FilledWall disc K loops)
local notation "XX" => (V×(U×Bool))
local notation "Old" => (oldFilledSite disc K (R:=Bool))

local instance instMulActionQuotientSubgroupFilledOrbitVertex_wNCubeFilledChamberCombination : MulAction Quo V := filledOrbitGroupAction disc K

theorem filled_glue_preserves_chamber_models [Finite U] {B : Graded V} {k : ℕ} {P : PartialChamberSheets B U}
    {label : W→Z} {N : Z→Finset Z} {paint : (V×U)→Z→Fin (k+1)} {j : Fin (k+1)}
    (S : FilledColorCut disc K loops P label N k paint j)
    (M : FilledBoundaryMatching disc K loops P label N k paint j)
    (D : FilledPanelDynamics disc K loops P label paint)
    (moves : letI := filledColorBoundaryAction disc K loops P label paint j D
      ∀ (g : Quo) b d,M.join (g • b,d)=(g • (M.join (b,d)).1,(M.join (b,d)).2))
    (L : LocalFamily seeds) (images : ∀ c : Finset (Orientation seeds),Good c →
      Finite ((stabilizer c).map (QuotientGroup.mk' K)))
    (δ : ℕ) (hypGraph : Rips.FourPoint (filledMetric disc K loops) δ) (radius : S.radius=4*δ)
    (combine : AlmostMalnormalTreeCombination) {T : Type} :
    letI := WNPlane.projectLaw Quo
    letI := filledPanelSiteAction disc K loops P label paint D
    let Q := filledGlueColor disc K loops S M
    let E := filledGlueDynamics disc K loops S M D moves
    letI := filledPanelSiteAction disc K loops Q label (filledFactorPaint disc K paint) E
    ∀ {ev : T→Quo} (m : MullerSchupp.CenterGeometry.Marking ev) (Δ : ℕ),Rips.FourPoint (wordDistance m) Δ →
      (∀ x : V×U,VirtualFiniteSpecialModel (MulAction.stabilizer Quo (reachedSites P.liftedEdge x))) →
      ∀ o : XX,VirtualFiniteSpecialModel (MulAction.stabilizer Quo (reachedSites Q.liftedEdge o)) := by
  let _ := WNPlane.projectLaw Quo
  let _ := filledPanelSiteAction disc K loops P label paint D
  let _ := filledColorBoundaryAction disc K loops P label paint j D
  intro Q E
  let _ := filledPanelSiteAction disc K loops Q label (filledFactorPaint disc K paint) E
  intro ev m Δ hyp oldSpecial o
  let R := reachedSites Q.liftedEdge o
  let C := MulAction.stabilizer Quo R
  let X := ContainedSheetRegions P.withConstantBit.liftedEdge R
  let go := filled_old_lifts_move disc K loops S M D moves
  let _ : MulAction C X :=
    containedSheetRegionAction P.withConstantBit.liftedEdge (fun h {_ _}=>go h) R
  let tree := containedSheetGraph P.withConstantBit.liftedEdge Q.liftedEdge (fun {_ _}=>Q.lifted_edge_symm) R
  let key := colorBoundaryOfPanel disc K loops P label paint j
  obtain ⟨isTree,acts,safe,compact⟩ := filled_glued_chamber_tree_action disc K loops S M D moves L o
  have near : ∀ a b,(filledWallProximity disc K loops (4*δ)).Adj a b → label b∈N (label a) := by
    simpa only [radius] using S.near
  have incident {u v w : X} (vu : tree.Adj v u) (vw : tree.Adj v w) (different : u≠w) :
      Finite (edgeGroup C v u⊓edgeGroup C v w : Subgroup C) := by
    obtain ⟨a⟩ := filled_tree_edge_has_seam disc K loops S M vu
    obtain ⟨b⟩ := filled_tree_edge_has_seam disc K loops S M vw
    have middle := a.leftRegion.trans b.leftRegion.symm
    have distinct : reachedSites P.withConstantBit.liftedEdge a.y≠reachedSites P.withConstantBit.liftedEdge b.y :=
      fun eq=>different (Subtype.ext (Subtype.ext (a.rightRegion.symm.trans (eq.trans b.rightRegion))))
    have differ := filled_fresh_distinct_neighbors_have_distinct_keys disc K loops M middle distinct
      a.p a.q b.p b.q a.rightSite b.rightSite a.joined b.joined
    have old := ((filled_doubled_chambers_eq disc K P a.x b.x).mp middle).1
    have chambers : (key a.p).val.1=(key b.p).val.1 := by
      change reachedSites P.liftedEdge a.p.val.2=reachedSites P.liftedEdge b.p.val.2
      rw [a.leftSite,b.leftSite]
      exact old
    let F := MulAction.stabilizer Quo (key a.p)⊓MulAction.stabilizer Quo (key b.p)
    have _ : Finite F :=
      filled_color_distinct_component_groups_finite disc K loops P label paint j D S.geometry S.embed L images
        δ k hypGraph N near S.proper (fun {_ _}=>S.higher) (fun {_ _}=>S.matched) _ _ chambers differ
    have imageA := filled_tree_edge_group_image disc K loops S M D moves o a
    have imageB := filled_tree_edge_group_image disc K loops S M D moves o b
    let embed (h : (edgeGroup C v u⊓edgeGroup C v w : Subgroup C)) : F := ⟨h.val.val,by
      change h.val.val∈MulAction.stabilizer Quo (key a.p) ∧ h.val.val∈MulAction.stabilizer Quo (key b.p)
      rw [←imageA,←imageB]
      exact ⟨⟨h.val,h.property.1,rfl⟩,⟨h.val,h.property.2,rfl⟩⟩⟩
    exact Finite.of_injective embed (fun a b eq=>Subtype.ext (Subtype.ext (congrArg (fun c : F=>c.val) eq)))
  have edgeConditions (u v : X) (uv : tree.Adj u v) :
      (∃ R,SetConvex (wordDistance m) ((edgeGroup C u v).map C.subtype : Set Quo) R) ∧
        ∀ g : C,Infinite (edgeGroup C u v⊓(edgeGroup C u v).map (MulAut.conj g).toMonoidHom : Subgroup C) →
          g∈edgeGroup C u v := by
    obtain ⟨p⟩ := filled_tree_edge_has_seam disc K loops S M uv
    refine ⟨?_,almost_malnormal_from_finite_incident_stabilizers isTree (fun h {_ _}=>acts h) safe
      (fun {_ _ _}=>incident) uv⟩
    rw [filled_tree_edge_group_image disc K loops S M D moves o p]
    exact filled_color_boundary_group_quasiconvex disc K loops P label N k paint j D S.geometry S.embed L
      S.radius S.near (fun {_ _}=>S.higher) (fun {_ _}=>S.matched) images (key p.p) m Δ hyp
  have chamberQC : ∃ b,SetConvex (wordDistance m) (C.subtype.range : Set Quo) b := by
    rw [Subgroup.range_subtype]
    exact filled_chamber_group_quasiconvex disc K loops Q E.perm E.one E.mul (fun g {_ _}=>E.preserves g)
      L o S.geometry S.embed S.edges images m Δ hyp
  refine combine m Δ hyp C.subtype C.subtype_injective chamberQC tree isTree (fun h {_ _}=>acts h)
    safe compact edgeConditions ?_
  intro c
  obtain ⟨x,read⟩ := c.val.property
  let H := MulAction.stabilizer C c
  have equal : H.map C.subtype=MulAction.stabilizer Quo c.val.val :=
    contained_region_stabilizer_image P.withConstantBit.liftedEdge Q.liftedEdge (fun {_ _}=>Q.lifted_edge_symm)
      (fun h {_ _}=>go h) (fun h {_ _}=>E.preserves h) o c
  have ambientEq : MulAction.stabilizer Quo c.val.val=MulAction.stabilizer Quo (reachedSites P.liftedEdge (Old x)) := by
    rw [←read]
    ext g
    change g • reachedSites P.withConstantBit.liftedEdge x=reachedSites P.withConstantBit.liftedEdge x ↔
      g • reachedSites P.liftedEdge (Old x)=reachedSites P.liftedEdge (Old x)
    rw [←reached_sites_move P.withConstantBit.liftedEdge (fun h {_ _}=>go h),filled_doubled_chambers_eq disc K P]
    change (reachedSites P.liftedEdge (g • Old x)=reachedSites P.liftedEdge (Old x) ∧ x.2.2=x.2.2) ↔ _
    rw [reached_sites_move P.liftedEdge (fun h {_ _}=>D.preserves h)]
    exact and_iff_left rfl
  have virtual : VirtualFiniteSpecialModel (H.map C.subtype) :=
    (equal.trans ambientEq).symm ▸ oldSpecial (Old x)
  exact model_transport (H.equivMapOfInjective C.subtype C.subtype_injective).symm virtual

end
end WellNestedWordProblem.Geometry.Walls.CubicalCenter

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.filled_glue_preserves_chamber_models
