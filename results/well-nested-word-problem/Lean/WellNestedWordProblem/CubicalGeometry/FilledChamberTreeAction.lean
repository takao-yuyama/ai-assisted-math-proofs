import WellNestedWordProblem.CubicalGeometry.FilledColorGluing
import WellNestedWordProblem.CubicalGeometry.ContainedSheetDynamics
import WellNestedWordProblem.CubicalGeometry.RecenterdChamberTree

/-! The stabilizer of a glued chamber acts cocompactly
and without inversions on its tree of old chambers. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.CubicalGeometry.SquarePaths WellNestedWordProblem.CubicalGeometry.WallColoring WellNestedWordProblem.MalnormalSpecialQuotients WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling Relation
open scoped Pointwise
attribute [local instance] Electric.Combing.toGroup
set_option maxHeartbeats 2200000
noncomputable section

variable {G U Z : Type} [GroupLaw G] {seeds : List (Set G)}
variable (disc : Discrete seeds) (K : Subgroup G) [K.Normal] (loops : CubicalOrbitLoops seeds disc K)
local notation "Quo" => (G⧸K)
local notation "V" => (FilledOrbitVertex disc K)
local notation "W" => (FilledWall disc K loops)
local notation "Wall" => (filledWallOfGerm disc K loops)
local notation "XX" => (V×(U×Bool))
local notation "Old" => (oldFilledSite disc K (R:=Bool))

local instance instMulActionQuotientSubgroupFilledOrbitVertex_wNCubeFilledChamberTreeAction : MulAction Quo V := filledOrbitGroupAction disc K

theorem filled_old_lifts_move {B : Graded V} {k : ℕ} {P : PartialChamberSheets B U}
    {label : W→Z} {N : Z→Finset Z} {paint : (V×U)→Z→Fin (k+1)} {j : Fin (k+1)}
    (S : FilledColorCut disc K loops P label N k paint j)
    (M : FilledBoundaryMatching disc K loops P label N k paint j)
    (D : FilledPanelDynamics disc K loops P label paint)
    (moves : letI := filledColorBoundaryAction disc K loops P label paint j D
      ∀ (g : Quo) b d,M.join (g • b,d)=(g • (M.join (b,d)).1,(M.join (b,d)).2)) :
    letI := filledPanelSiteAction disc K loops (filledGlueColor disc K loops S M) label (filledFactorPaint disc K paint)
      (filledGlueDynamics disc K loops S M D moves)
    ∀ (g : Quo) {x y : XX},P.withConstantBit.liftedEdge x y → P.withConstantBit.liftedEdge (g • x) (g • y) := by
  let _ := filledPanelSiteAction disc K loops (filledGlueColor disc K loops S M) label (filledFactorPaint disc K paint)
      (filledGlueDynamics disc K loops S M D moves)
  intro g x y edge
  have old := D.preserves g (show P.liftedEdge (Old x) (Old y) from ⟨edge.1,edge.2.1⟩)
  exact ⟨old.1,old.2,edge.2.2⟩

theorem filled_glued_chamber_tree_action [Finite U] {B : Graded V} {k : ℕ} {P : PartialChamberSheets B U}
    {label : W→Z} {N : Z→Finset Z} {paint : (V×U)→Z→Fin (k+1)} {j : Fin (k+1)}
    (S : FilledColorCut disc K loops P label N k paint j)
    (M : FilledBoundaryMatching disc K loops P label N k paint j)
    (D : FilledPanelDynamics disc K loops P label paint)
    (moves : letI := filledColorBoundaryAction disc K loops P label paint j D
      ∀ (g : Quo) b d,M.join (g • b,d)=(g • (M.join (b,d)).1,(M.join (b,d)).2))
    (L : LocalFamily seeds) (o : XX) :
    let Q := filledGlueColor disc K loops S M
    let E := filledGlueDynamics disc K loops S M D moves
    letI := filledPanelSiteAction disc K loops Q label (filledFactorPaint disc K paint) E
    let C := MulAction.stabilizer Quo (reachedSites Q.liftedEdge o)
    letI := containedSheetRegionAction P.withConstantBit.liftedEdge
      (fun h {_ _}=>filled_old_lifts_move disc K loops S M D moves h) (reachedSites Q.liftedEdge o)
    let T := containedSheetGraph P.withConstantBit.liftedEdge Q.liftedEdge
      (fun {_ _}=>Q.lifted_edge_symm) (reachedSites Q.liftedEdge o)
    T.IsTree ∧ (∀ (g : C) {x y},T.Adj x y → T.Adj (g • x) (g • y)) ∧ WithoutInversions C T ∧ Cocompact (A:=C) T := by
  intro Q E
  let _ := filledPanelSiteAction disc K loops Q label (filledFactorPaint disc K paint) E
  intro C
  let go := filled_old_lifts_move disc K loops S M D moves
  let _ := containedSheetRegionAction P.withConstantBit.liftedEdge (fun h {_ _}=>go h) (reachedSites Q.liftedEdge o)
  intro T
  let r := P.withConstantBit.liftedEdge
  let n := Q.liftedEdge
  let a := M.fresh disc K loops
  have sub {x y : XX} (h : r x y) : n x y := ⟨h.1,.inl h.2⟩
  have split {x y : XX} (h : n x y) : r x y ∨ a x y :=
    (show P.withConstantBit.edge x.1 y.1 x.2 y.2 ∨ a x y from h.2).elim (fun e=>.inl ⟨h.1,e⟩) Or.inr
  have freshMoves (g : Quo) {x y : XX} (h : a x y) : a (g • x) (g • y) :=
    filled_fresh_moves disc K loops S M D moves g h
  refine ⟨?_,contained_sheet_graph_moves r n (fun g {_ _}=>go g) (fun g {_ _}=>E.preserves g)
      (fun {_ _}=>Q.lifted_edge_symm) _,?_,?_⟩
  · have centers (v : V) : ∃ B' : Graded V,B'.edge=B.edge ∧ B'.level v=0 :=
      ⟨filledGrading disc K S.geometry S.embed loops v,S.edges.symm,
        filled_depth_at_root disc K S.geometry S.embed loops v⟩
    apply CubicalGeometry.SquarePaths.recentered_gluing_chamber_tree P.withConstantBit (fun x y s t=>a (x,s) (y,t))
      (fun {_ _} _ _ _=>⟨filled_fresh_symmetric disc K loops M,filled_fresh_symmetric disc K loops M⟩)
      (fun {_ _} _ {_ _ _} l r=>congrArg Prod.snd (filled_fresh_unique disc K loops S M l r))
      (fun {_ _} e {_ _ _} old fresh=>?_)
      (fun {_ _ _ _} _ _ _ _ ne _ {_ _ _} l r=>ne (congrArg Prod.fst (filled_fresh_unique disc K loops S M l r)))
      (fun {_ _ _ _} a b _ d ne diag {_ _ _}=>filled_fresh_completes_mixed_square disc K loops S M a b d ne diag)
      centers o
    rename_i x y s t u
    obtain ⟨f,atX,atY,colour,_⟩ := filled_fresh_reads disc K loops M S fresh
    have greater := S.higher (show P.liftedEdge (x,s.1) (y,t.1) from ⟨e,old.1⟩) f atX atY
    rw [colour] at greater
    exact lt_irrefl _ greater
  · refine contained_chamber_without_inversions (fun {_ _}=>P.withConstantBit.lifted_edge_symm)
      (fun {_ _}=>Q.lifted_edge_symm) (fun {_ _}=>split) (fun g {_ _}=>go g) (fun x : XX=>x.2.2)
      (fun _ _=>rfl) (fun {_ _} h=>h.2.2) (fun {x y} h=>?_) _
    have atY := filled_fresh_flips_bit disc K loops M h
    have impossible (d : Bool) : d≠ !d := by cases d <;> decide
    exact fun eq=>impossible x.2.2 (eq.trans atY)
  · exact contained_chamber_action_cocompact (fun {_ _}=>P.withConstantBit.lifted_edge_symm)
      (fun {_ _}=>Q.lifted_edge_symm) (fun {_ _}=>sub) (fun {_ _}=>split) (fun g {_ _}=>go g)
      (fun g {_ _}=>E.preserves g) (fun g {_ _}=>freshMoves g) (fun {_ _ _}=>filled_fresh_unique disc K loops S M)
      (sheet_site_orbit_bank E.perm E.one E.mul (filled_vertices_have_finite_orbit_bank disc K L)) o

end
end WellNestedWordProblem.Geometry.Walls.CubicalCenter

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.filled_glued_chamber_tree_action
