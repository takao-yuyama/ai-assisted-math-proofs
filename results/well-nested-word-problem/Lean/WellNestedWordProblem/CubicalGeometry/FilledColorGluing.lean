import WellNestedWordProblem.CubicalGeometry.FilledFreshSquares
import WellNestedWordProblem.CubicalGeometry.GluedChamberTree
import WellNestedWordProblem.CubicalGeometry.EquivariantReferenceGerms
import WellNestedWordProblem.CubicalGeometry.FilledRegularFactors

/-! The actual whole-boundary pairing extends the old matching by
one colour. The extra bit is kept on old edges and flipped
on the new ones. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.CubicalGeometry.SquarePaths WellNestedWordProblem.CubicalGeometry.WallColoring Relation
attribute [local instance] Electric.Combing.toGroup
set_option maxHeartbeats 2500000
noncomputable section

variable {G U Z : Type} [GroupLaw G] {seeds : List (Set G)}
variable (disc : Discrete seeds) (K : Subgroup G) (loops : CubicalOrbitLoops seeds disc K)

local notation "Quo" => (G⧸K)
local notation "V" => (FilledOrbitVertex disc K)
local notation "E" => (FilledOrbitGerm disc K)
local notation "W" => (FilledWall disc K loops)
local notation "Src" => (filledGermSource disc K)
local notation "Dst" => (filledGermTarget disc K)
local notation "Rev" => (reverseFilledGerm disc K)
local notation "Wall" => (filledWallOfGerm disc K loops)
local notation "XX" => (V×(U×Bool))
local notation "Old" => (oldFilledSite disc K)

private theorem separate_filled_glued_edge {B : Graded V} {k : ℕ} {P : PartialChamberSheets B U}
    {label : W→Z} {N : Z→Finset Z} {paint : (V×U)→Z→Fin (k+1)} {j : Fin (k+1)}
    (S : FilledColorCut disc K loops P label N k paint j)
    (M : FilledBoundaryMatching disc K loops P label N k paint j) {x y : V}
    (adj : B.edge x y) {s t u : U×Bool} (old : P.withConstantBit.edge x y s t)
    (fresh : M.fresh disc K loops (x,s) (y,u)) : False := by
  obtain ⟨e,atX,atY,colour,_⟩ := filled_fresh_reads disc K loops M S fresh
  have lt := S.higher (show P.liftedEdge (x,s.1) (y,t.1) from ⟨adj,old.1⟩) e atX atY
  exact (lt_irrefl j) (colour ▸ lt)

def filledGlueColor {B : Graded V} {k : ℕ} {P : PartialChamberSheets B U}
    {label : W→Z} {N : Z→Finset Z} {paint : (V×U)→Z→Fin (k+1)} {j : Fin (k+1)}
    (S : FilledColorCut disc K loops P label N k paint j)
    (M : FilledBoundaryMatching disc K loops P label N k paint j) : PartialChamberSheets B (U×Bool) :=
  P.withConstantBit.addColor (fun x y s t=>M.fresh disc K loops (x,s) (y,t))
    (fun {_ _} _ _ _=>⟨filled_fresh_symmetric disc K loops M,filled_fresh_symmetric disc K loops M⟩)
    (fun {_ _} _ {_ _ _} a b=>congrArg Prod.snd (filled_fresh_unique disc K loops S M a b))
    (fun {_ _} e {_ _ _}=>separate_filled_glued_edge disc K loops S M e)
    (fun {_ _ _ _} _ _ _ _ ne _ {_ _ _} a b=>ne (congrArg Prod.fst (filled_fresh_unique disc K loops S M a b)))
    (fun {_ _ _ _} a b _ d ne diag {_ _ _}=>filled_fresh_completes_mixed_square disc K loops S M a b d ne diag)

theorem filled_glue_color_reads {B : Graded V} {k : ℕ} {P : PartialChamberSheets B U}
    {label : W→Z} {N : Z→Finset Z} {paint : (V×U)→Z→Fin (k+1)} {j : Fin (k+1)}
    (S : FilledColorCut disc K loops P label N k paint j)
    (M : FilledBoundaryMatching disc K loops P label N k paint j)
    {x y : XX} (edge : (filledGlueColor disc K loops S M).liftedEdge x y)
    (e : E) (source : Src e=x.1) (target : Dst e=y.1) :
    j≤paint (Old x) (label (Wall e)) ∧ Same N (k+1) (paint (Old x)) (paint (Old y)) (label (Wall e)) := by
  have cases_ : P.withConstantBit.edge x.1 y.1 x.2 y.2 ∨ M.fresh disc K loops x y := edge.2
  rcases cases_ with old|fresh
  · have goes : P.liftedEdge (Old x) (Old y) := ⟨edge.1,old.1⟩
    exact ⟨(S.higher goes e source target).le,S.matched goes e source target⟩
  · obtain ⟨f,atX,atY,colour,type⟩ := filled_fresh_reads disc K loops M S fresh
    have equal := filled_germs_same_endpoints disc K S.geometry S.embed loops (source.trans atX.symm)
      (target.trans atY.symm)
    subst e
    exact ⟨colour.ge,type⟩

theorem filled_glue_color_total {B : Graded V} {k : ℕ} {P : PartialChamberSheets B U}
    {label : W→Z} {N : Z→Finset Z} {paint : (V×U)→Z→Fin (k+1)} {j : Fin (k+1)}
    (S : FilledColorCut disc K loops P label N k paint j)
    (M : FilledBoundaryMatching disc K loops P label N k paint j)
    (x : XX) (e : E) (source : Src e=x.1) (level : j≤paint (Old x) (label (Wall e))) :
    ∃ t : U×Bool,(filledGlueColor disc K loops S M).liftedEdge x (Dst e,t) := by
  rcases eq_or_lt_of_le level with on|above
  · obtain ⟨t,fresh⟩ := filled_fresh_at_germ disc K loops S M e x.2.1 x.2.2 (by rw [source]; exact on.symm)
    have pre : (Src e,(x.2.1,x.2.2))=x := Prod.ext source Prod.mk.eta
    have adj : B.edge x.1 (Dst e) := by rw [S.edges,←source]; exact filled_germ_is_adjacent disc K e
    exact ⟨t,adj,.inr (pre ▸ fresh)⟩
  · obtain ⟨t,eOld⟩ := S.totalHigher (Old x) e source above
    exact ⟨(t,x.2.2),eOld.1,.inl ⟨eOld.2,rfl⟩⟩

theorem filled_glue_color_has_tree {B : Graded V} {k : ℕ} {P : PartialChamberSheets B U}
    {label : W→Z} {N : Z→Finset Z} {paint : (V×U)→Z→Fin (k+1)} {j : Fin (k+1)}
    (S : FilledColorCut disc K loops P label N k paint j)
    (M : FilledBoundaryMatching disc K loops P label N k paint j) (o : XX) (rooted : B.level o.1=0) :
    let glued := filledGlueColor disc K loops S M
    (contractedSheetGraph (glued.componentGrading o rooted).walkGraph
      (oldEdgesInChamber P.withConstantBit glued o)).IsTree := by
  have centers (v : V) : ∃ B' : Graded V,B'.edge=B.edge ∧ B'.level v=0 :=
    ⟨filledGrading disc K S.geometry S.embed loops v,S.edges.symm,
      filled_depth_at_root disc K S.geometry S.embed loops v⟩
  exact CubicalGeometry.SquarePaths.one_color_glued_chamber_tree P.withConstantBit (fun x y s t=>M.fresh disc K loops (x,s) (y,t))
    (fun {_ _} _ _ _=>⟨filled_fresh_symmetric disc K loops M,filled_fresh_symmetric disc K loops M⟩)
    (fun {_ _} _ {_ _ _} a b=>congrArg Prod.snd (filled_fresh_unique disc K loops S M a b))
    (fun {_ _} e {_ _ _}=>separate_filled_glued_edge disc K loops S M e)
    (fun {_ _ _ _} _ _ _ _ ne _ {_ _ _} a b=>ne (congrArg Prod.fst (filled_fresh_unique disc K loops S M a b)))
    (fun {_ _ _ _} a b _ d ne diag {_ _ _}=>filled_fresh_completes_mixed_square disc K loops S M a b d ne diag)
    centers o rooted

variable [K.Normal]
local instance instMulActionQuotientSubgroupFilledOrbitVertex_wNCubeFilledColourGluing : MulAction Quo V := filledOrbitGroupAction disc K
local instance instMulActionQuotientSubgroupFilledOrbitGerm_wNCubeFilledColourGluing : MulAction Quo E := filledGermGroupAction disc K
local instance instMulActionQuotientSubgroupFilledWall_wNCubeFilledColourGluing : MulAction Quo W := filledWallAction disc K loops

theorem filled_fresh_moves {B : Graded V} {k : ℕ} {P : PartialChamberSheets B U}
    {label : W→Z} {N : Z→Finset Z} {paint : (V×U)→Z→Fin (k+1)} {j : Fin (k+1)}
    (S : FilledColorCut disc K loops P label N k paint j)
    (M : FilledBoundaryMatching disc K loops P label N k paint j)
    (D : FilledPanelDynamics disc K loops P label paint) :
    letI := filledColorBoundaryAction disc K loops P label paint j D
    (∀ (g : Quo) b d,M.join (g • b,d)=(g • (M.join (b,d)).1,(M.join (b,d)).2)) →
    ∀ (g : Quo) {x y : XX},M.fresh disc K loops x y →
      M.fresh disc K loops (g • x.1,(D.perm g x.1 x.2.1,x.2.2)) (g • y.1,(D.perm g y.1 y.2.1,y.2.2)) := by
  let _ := filledPanelSiteAction disc K loops P label paint D
  let _ := filledColorBoundaryAction disc K loops P label paint j D
  let _ := filledColorPanelAction disc K loops P label paint j D
  intro moves g x y fresh
  obtain ⟨p,q,atX,atY,reverse,read⟩ := fresh
  have first := congrArg (g • ·) atX
  have second := congrArg (g • ·) atY
  let key := colorBoundaryOfPanel disc K loops P label paint j
  have natural (r : FilledColorPanel disc K loops P label paint j) : key (g • r)=g • key r :=
    Subtype.ext (filled_color_panel_key_moves disc K loops P label paint j D g r)
  refine ⟨g • p,g • q,first,second,?_,?_⟩
  · change g • q.val.1=Rev (g • p.val.1)
    rw [reverse,filled_reverse_germ_moves disc K loops S.geometry S.embed]
  · change M.join (key (g • p),x.2.2)=(key (g • q),y.2.2)
    rw [natural,natural,moves,read]

def filledGlueDynamics {B : Graded V} {k : ℕ} {P : PartialChamberSheets B U}
    {label : W→Z} {N : Z→Finset Z} {paint : (V×U)→Z→Fin (k+1)} {j : Fin (k+1)}
    (S : FilledColorCut disc K loops P label N k paint j)
    (M : FilledBoundaryMatching disc K loops P label N k paint j)
    (D : FilledPanelDynamics disc K loops P label paint)
    (moves : letI := filledColorBoundaryAction disc K loops P label paint j D
      ∀ (g : Quo) b d,M.join (g • b,d)=(g • (M.join (b,d)).1,(M.join (b,d)).2)) :
    FilledPanelDynamics disc K loops (filledGlueColor disc K loops S M) label (filledFactorPaint disc K paint) where
  perm := sheetActionWithBit D.perm
  one := sheet_action_with_bit_one D.perm D.one
  mul := sheet_action_with_bit_mul D.perm D.mul
  edgeGraph := D.edgeGraph
  preserves g {x y} h := by
    have cases_ : P.withConstantBit.edge x.1 y.1 x.2 y.2 ∨ M.fresh disc K loops x y := h.2
    have adjacent : B.edge (g • x.1) (g • y.1) := by
      rw [D.edgeGraph]
      obtain ⟨e,atX,atY⟩ := filled_adjacency_has_germ disc K (D.edgeGraph ▸ h.1 : (filledOrbitGraph disc K loops).Adj x.1 y.1)
      rw [←atX,←atY,←filled_germ_source_moves,←filled_germ_target_moves]
      exact filled_germ_is_adjacent disc K (g • e)
    refine ⟨adjacent,?_⟩
    rcases cases_ with old|fresh
    · have step : P.liftedEdge (Old x) (Old y) := ⟨h.1,old.1⟩
      exact .inl ⟨(D.preserves g step).2,old.2⟩
    · exact .inr (filled_fresh_moves disc K loops S M D moves g fresh)
  color g x := D.color g (Old x)

end
end WellNestedWordProblem.Geometry.Walls.CubicalCenter

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.filled_glue_color_total
#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.filled_glue_color_has_tree
#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.filledGlueDynamics
