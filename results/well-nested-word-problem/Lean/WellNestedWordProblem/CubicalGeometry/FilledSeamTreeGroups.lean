import WellNestedWordProblem.CubicalGeometry.FilledEdgeGroupGeometry
import WellNestedWordProblem.CubicalGeometry.FilledChamberTreeAction
import WellNestedWordProblem.CubicalGeometry.ContainedRegionGroups
import WellNestedWordProblem.MalnormalSpecialQuotients.IncidentTreeStabilizers

/-! The image in the ambient group of an edge stabilizer of a
gluing tree is the stabilizer of its actual boundary component. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.CubicalGeometry.SquarePaths WellNestedWordProblem.CubicalGeometry.WallColoring WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling Relation
open scoped Pointwise
attribute [local instance] Electric.Combing.toGroup
set_option maxHeartbeats 3100000
noncomputable section

variable {G U Z : Type} [GroupLaw G] {seeds : List (Set G)}
variable (disc : Discrete seeds) (K : Subgroup G) (loops : CubicalOrbitLoops seeds disc K)

local notation "Quo" => (G⧸K)
local notation "V" => (FilledOrbitVertex disc K)
local notation "W" => (FilledWall disc K loops)
local notation "Rev" => (reverseFilledGerm disc K)
local notation "XX" => (V×(U×Bool))
local notation "Old" => (oldFilledSite disc K (R:=Bool))

structure FilledSeamWitness {B : Graded V} {k : ℕ} {P : PartialChamberSheets B U}
    {label : W→Z} {N : Z→Finset Z} {paint : (V×U)→Z→Fin (k+1)} {j : Fin (k+1)}
    (M : FilledBoundaryMatching disc K loops P label N k paint j)
    {R : Set XX} (a b : ContainedSheetRegions P.withConstantBit.liftedEdge R) where
  x : XX
  y : XX
  p : FilledColorPanel disc K loops P label paint j
  q : FilledColorPanel disc K loops P label paint j
  leftRegion : reachedSites P.withConstantBit.liftedEdge x=a.val.val
  rightRegion : reachedSites P.withConstantBit.liftedEdge y=b.val.val
  leftSite : p.val.2=Old x
  rightSite : q.val.2=Old y
  opposite : q.val.1=Rev p.val.1
  joined : M.join (colorBoundaryOfPanel disc K loops P label paint j p,x.2.2)=
    (colorBoundaryOfPanel disc K loops P label paint j q,y.2.2)

theorem filled_tree_edge_has_seam {B : Graded V} {k : ℕ} {P : PartialChamberSheets B U}
    {label : W→Z} {N : Z→Finset Z} {paint : (V×U)→Z→Fin (k+1)} {j : Fin (k+1)}
    (S : FilledColorCut disc K loops P label N k paint j)
    (M : FilledBoundaryMatching disc K loops P label N k paint j)
    {R : Set XX} {a b : ContainedSheetRegions P.withConstantBit.liftedEdge R}
    (edge : (containedSheetGraph P.withConstantBit.liftedEdge (filledGlueColor disc K loops S M).liftedEdge
      (fun {_ _}=> (filledGlueColor disc K loops S M).lifted_edge_symm) R).Adj a b) :
    Nonempty (FilledSeamWitness disc K loops M a b) := by
  let T := filledGlueColor disc K loops S M
  have split {x y : XX} (h : T.liftedEdge x y) :
      P.withConstantBit.liftedEdge x y ∨ M.fresh disc K loops x y :=
    (show P.withConstantBit.edge x.1 y.1 x.2 y.2 ∨ M.fresh disc K loops x y from h.2).elim
      (fun e=>.inl ⟨h.1,e⟩) Or.inr
  obtain ⟨x,hx,y,hy,⟨p,q,left,right,opposite,joined⟩⟩ :=
    contained_edge_is_fresh (fun {_ _}=>P.withConstantBit.lifted_edge_symm)
      (fun {_ _}=>T.lifted_edge_symm) (fun {_ _}=>split) edge
  exact ⟨⟨x,y,p,q,congrArg (fun c=>c.val) (sheet_region_of_member P.withConstantBit.liftedEdge
    (fun {_ _}=>P.withConstantBit.lifted_edge_symm) a.val hx),
    congrArg (fun c=>c.val) (sheet_region_of_member P.withConstantBit.liftedEdge
      (fun {_ _}=>P.withConstantBit.lifted_edge_symm) b.val hy),left,right,opposite,joined⟩⟩

variable [K.Normal]
local instance instMulActionQuotientSubgroupFilledOrbitVertex_wNCubeFilledSeamTreeGroups : MulAction Quo V := filledOrbitGroupAction disc K

theorem filled_tree_edge_group_image {B : Graded V} {k : ℕ} {P : PartialChamberSheets B U}
    {label : W→Z} {N : Z→Finset Z} {paint : (V×U)→Z→Fin (k+1)} {j : Fin (k+1)}
    (S : FilledColorCut disc K loops P label N k paint j)
    (M : FilledBoundaryMatching disc K loops P label N k paint j)
    (D : FilledPanelDynamics disc K loops P label paint)
    (moves : letI := filledColorBoundaryAction disc K loops P label paint j D
      ∀ (g : Quo) b d,M.join (g • b,d)=(g • (M.join (b,d)).1,(M.join (b,d)).2))
    (o : XX) :
    letI := filledColorBoundaryAction disc K loops P label paint j D
    let Q := filledGlueColor disc K loops S M
    let E := filledGlueDynamics disc K loops S M D moves
    letI := filledPanelSiteAction disc K loops Q label (filledFactorPaint disc K paint) E
    let R := reachedSites Q.liftedEdge o
    let C := MulAction.stabilizer Quo R
    letI := containedSheetRegionAction P.withConstantBit.liftedEdge
      (fun h {_ _}=>filled_old_lifts_move disc K loops S M D moves h) R
    ∀ {a b : ContainedSheetRegions P.withConstantBit.liftedEdge R}
      (seam : FilledSeamWitness disc K loops M a b),
      (edgeGroup C a b).map C.subtype=
        MulAction.stabilizer Quo (colorBoundaryOfPanel disc K loops P label paint j seam.p) := by
  let _ := filledColorBoundaryAction disc K loops P label paint j D
  intro Q E
  let _ := filledPanelSiteAction disc K loops Q label (filledFactorPaint disc K paint) E
  intro R C
  let go := filled_old_lifts_move disc K loops S M D moves
  let _ := containedSheetRegionAction P.withConstantBit.liftedEdge (fun h {_ _}=>go h) R
  intro a b seam
  let compare (g : Quo) := filled_fresh_pair_stabilizer disc K loops S M D moves
    g seam.x seam.y seam.p seam.q seam.leftSite seam.rightSite seam.opposite seam.joined
  ext g
  constructor
  · rintro ⟨h,⟨left,right⟩,rfl⟩
    apply (compare h.val).mp
    rw [seam.leftRegion,seam.rightRegion]
    exact ⟨congrArg (fun c : ContainedSheetRegions P.withConstantBit.liftedEdge R=>c.val.val)
      (show h • a=a from left),congrArg (fun c : ContainedSheetRegions P.withConstantBit.liftedEdge R=>c.val.val)
      (show h • b=b from right)⟩
  · intro fixed
    obtain ⟨left,right⟩ := (compare g).mpr fixed
    rw [seam.leftRegion] at left
    rw [seam.rightRegion] at right
    have mapA := contained_region_stabilizer_image P.withConstantBit.liftedEdge Q.liftedEdge
      (fun {_ _}=>Q.lifted_edge_symm) (fun h {_ _}=>go h) (fun h {_ _}=>E.preserves h) o a
    have image : g∈(MulAction.stabilizer C a).map C.subtype := by
      rw [mapA]
      exact left
    obtain ⟨h,hold,read⟩ := image
    have fixedB : h • b=b := by
      apply Subtype.ext
      apply Subtype.ext
      change h.val • b.val.val=b.val.val
      rwa [show h.val=g from read]
    exact ⟨h,⟨hold,fixedB⟩,read⟩

end
end WellNestedWordProblem.Geometry.Walls.CubicalCenter

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.filled_tree_edge_group_image
