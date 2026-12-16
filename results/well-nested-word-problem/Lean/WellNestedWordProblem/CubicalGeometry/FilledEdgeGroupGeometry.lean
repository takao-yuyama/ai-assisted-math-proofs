import WellNestedWordProblem.CubicalGeometry.FilledColorGluing
import WellNestedWordProblem.CubicalGeometry.RefinedBoundaryFibers

/-! Two old chambers on opposite sides of a seam recover its
oriented boundary. Distinct adjacent chambers therefore give
distinct boundary components, and edge and boundary stabilizers
agree. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.CubicalGeometry.SquarePaths WellNestedWordProblem.CubicalGeometry.WallColoring Relation
open scoped Pointwise
attribute [local instance] Electric.Combing.toGroup
set_option maxHeartbeats 2600000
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
local notation "Side" => (filledDirectedSide disc K loops)
local notation "XX" => (V×(U×Bool))
local notation "Old" => (oldFilledSite disc K (R:=Bool))

theorem filled_doubled_chambers_eq {B : Graded V} (P : PartialChamberSheets B U) (x y : XX) :
    reachedSites P.withConstantBit.liftedEdge x=reachedSites P.withConstantBit.liftedEdge y ↔
      reachedSites P.liftedEdge (Old x)=reachedSites P.liftedEdge (Old y) ∧ x.2.2=y.2.2 := by
  constructor
  · intro eq
    have there : y∈reachedSites P.withConstantBit.liftedEdge y := ReflTransGen.refl
    rw [←eq] at there
    obtain ⟨path,bit⟩ := (filled_factor_lifted_reach disc K P x y).mp there
    exact ⟨reached_sites_eq_of_reach P.liftedEdge (fun {_ _}=>P.lifted_edge_symm) path,bit⟩
  · rintro ⟨eq,bit⟩
    have mem : Old y∈reachedSites P.liftedEdge (Old y) := ReflTransGen.refl
    rw [←eq] at mem
    exact reached_sites_eq_of_reach P.withConstantBit.liftedEdge
      (fun {_ _}=>P.withConstantBit.lifted_edge_symm) ((filled_factor_lifted_reach disc K P x y).mpr ⟨mem,bit⟩)

theorem same_old_chambers_give_same_boundary {B : Graded V} {k : ℕ} {P : PartialChamberSheets B U}
    {label : W→Z} {N : Z→Finset Z} {paint : (V×U)→Z→Fin (k+1)} {j : Fin (k+1)}
    (S : FilledColorCut disc K loops P label N k paint j)
    (p q p' q' : FilledColorPanel disc K loops P label paint j)
    (face : q.val.1=Rev p.val.1) (face' : q'.val.1=Rev p'.val.1)
    (left : reachedSites P.liftedEdge p.val.2=reachedSites P.liftedEdge p'.val.2)
    (right : reachedSites P.liftedEdge q.val.2=reachedSites P.liftedEdge q'.val.2) :
    colorBoundaryOfPanel disc K loops P label paint j p=colorBoundaryOfPanel disc K loops P label paint j p' := by
  have leftReach : ReflTransGen P.liftedEdge p'.val.2 p.val.2 := by
    change p.val.2∈reachedSites P.liftedEdge p'.val.2
    rw [←left]
    exact ReflTransGen.refl
  have rightReach : ReflTransGen P.liftedEdge q'.val.2 q.val.2 := by
    change q.val.2∈reachedSites P.liftedEdge q'.val.2
    rw [←right]
    exact ReflTransGen.refl
  have inside := partial_chamber_lies_on_boundary_side disc K loops S.geometry S.embed P S.edges
    (filled_color_panel_missing disc K loops P label paint j p') leftReach
  have outside := partial_chamber_lies_on_boundary_side disc K loops S.geometry S.embed P S.edges
    (filled_color_panel_missing disc K loops P label paint j q') rightReach
  rw [face',filled_reverse_directed_side] at outside
  have ends : Dst p.val.1=q.val.2.1 := (filled_germ_reverse_source disc K p.val.1).symm.trans
    ((congrArg Src face).symm.trans q.property.1)
  have other := filled_crossing_germ_reads_same_side disc K loops S.geometry S.embed p'.val.1 p.val.1
    (p.property.1.symm ▸ inside) (ends.symm ▸ outside)
  exact Subtype.ext (Prod.ext left (Subtype.ext other))

theorem filled_fresh_distinct_neighbors_have_distinct_keys {B : Graded V} {k : ℕ} {P : PartialChamberSheets B U}
    {label : W→Z} {N : Z→Finset Z} {paint : (V×U)→Z→Fin (k+1)} {j : Fin (k+1)}
    (M : FilledBoundaryMatching disc K loops P label N k paint j)
    {x y x' z : XX} (central : reachedSites P.withConstantBit.liftedEdge x=reachedSites P.withConstantBit.liftedEdge x')
    (distinct : reachedSites P.withConstantBit.liftedEdge y≠reachedSites P.withConstantBit.liftedEdge z)
    (p q p' q' : FilledColorPanel disc K loops P label paint j)
    (target : q.val.2=Old y) (target' : q'.val.2=Old z)
    (joins : M.join (colorBoundaryOfPanel disc K loops P label paint j p,x.2.2)=
      (colorBoundaryOfPanel disc K loops P label paint j q,y.2.2))
    (joins' : M.join (colorBoundaryOfPanel disc K loops P label paint j p',x'.2.2)=
      (colorBoundaryOfPanel disc K loops P label paint j q',z.2.2)) :
    colorBoundaryOfPanel disc K loops P label paint j p≠colorBoundaryOfPanel disc K loops P label paint j p' := by
  intro eq
  have bit := ((filled_doubled_chambers_eq disc K P x x').mp central).2
  have equal : (colorBoundaryOfPanel disc K loops P label paint j q,y.2.2)=
      (colorBoundaryOfPanel disc K loops P label paint j q',z.2.2) := by
    rw [←joins,←joins',eq,bit]
  apply distinct
  apply (filled_doubled_chambers_eq disc K P y z).mpr
  have one : reachedSites P.liftedEdge q.val.2=reachedSites P.liftedEdge q'.val.2 :=
    congrArg (fun r=>r.1.val.1) equal
  have bits : y.2.2=z.2.2 := congrArg
    (fun r : FilledColorBoundary disc K loops P label paint j×Bool=>r.2) equal
  exact ⟨by rw [←target,←target']; exact one,bits⟩

variable [K.Normal]
local instance instMulActionQuotientSubgroupFilledOrbitVertex_wNCubeFilledEdgeGroupGeometry : MulAction Quo V := filledOrbitGroupAction disc K
local instance instMulActionQuotientSubgroupFilledOrbitGerm_wNCubeFilledEdgeGroupGeometry : MulAction Quo E := filledGermGroupAction disc K

theorem filled_fresh_pair_stabilizer {B : Graded V} {k : ℕ} {P : PartialChamberSheets B U}
    {label : W→Z} {N : Z→Finset Z} {paint : (V×U)→Z→Fin (k+1)} {j : Fin (k+1)}
    (S : FilledColorCut disc K loops P label N k paint j)
    (M : FilledBoundaryMatching disc K loops P label N k paint j)
    (D : FilledPanelDynamics disc K loops P label paint)
    (moves : letI := filledColorBoundaryAction disc K loops P label paint j D
      ∀ (g : Quo) b d,M.join (g • b,d)=(g • (M.join (b,d)).1,(M.join (b,d)).2)) :
    letI := filledPanelSiteAction disc K loops P label paint D
    letI := filledColorPanelAction disc K loops P label paint j D
    letI := filledColorBoundaryAction disc K loops P label paint j D
    letI := filledPanelSiteAction disc K loops (filledGlueColor disc K loops S M) label (filledFactorPaint disc K paint)
      (filledGlueDynamics disc K loops S M D moves)
    ∀ (g : Quo) (x y : XX) (p q : FilledColorPanel disc K loops P label paint j),
      p.val.2=Old x → q.val.2=Old y → q.val.1=Rev p.val.1 →
      M.join (colorBoundaryOfPanel disc K loops P label paint j p,x.2.2)=
        (colorBoundaryOfPanel disc K loops P label paint j q,y.2.2) →
      ((g • reachedSites P.withConstantBit.liftedEdge x=reachedSites P.withConstantBit.liftedEdge x ∧
        g • reachedSites P.withConstantBit.liftedEdge y=reachedSites P.withConstantBit.liftedEdge y) ↔
        g • colorBoundaryOfPanel disc K loops P label paint j p=colorBoundaryOfPanel disc K loops P label paint j p) := by
  let _ := filledPanelSiteAction disc K loops P label paint D
  let _ := filledColorPanelAction disc K loops P label paint j D
  let _ := filledColorBoundaryAction disc K loops P label paint j D
  let _ := filledPanelSiteAction disc K loops (filledGlueColor disc K loops S M) label (filledFactorPaint disc K paint)
    (filledGlueDynamics disc K loops S M D moves)
  intro g x y p q atX atY other joined
  let key := colorBoundaryOfPanel disc K loops P label paint j
  have onOld (h : Quo) {a b : XX} (e : P.withConstantBit.liftedEdge a b) :
      P.withConstantBit.liftedEdge (h • a) (h • b) := by
    have moved := D.preserves h (show P.liftedEdge (Old a) (Old b) from ⟨e.1,e.2.1⟩)
    exact ⟨moved.1,moved.2,e.2.2⟩
  have region (u : XX) :
      g • reachedSites P.withConstantBit.liftedEdge u=reachedSites P.withConstantBit.liftedEdge u ↔
      g • reachedSites P.liftedEdge (Old u)=reachedSites P.liftedEdge (Old u) := by
    rw [←reached_sites_move P.withConstantBit.liftedEdge (fun h {_ _}=>onOld h),filled_doubled_chambers_eq disc K P]
    change (reachedSites P.liftedEdge (g • Old u)=reachedSites P.liftedEdge (Old u) ∧ u.2.2=u.2.2) ↔ _
    rw [reached_sites_move P.liftedEdge (fun h {_ _}=>D.preserves h)]
    exact and_iff_left rfl
  have natural (p' : FilledColorPanel disc K loops P label paint j) : key (g • p')=g • key p' :=
    Subtype.ext (filled_color_panel_key_moves disc K loops P label paint j D g p')
  have opposite : (g • q).val.1=Rev (g • p).val.1 := by
    change g • q.val.1=Rev (g • p.val.1)
    rw [other,filled_reverse_germ_moves disc K loops S.geometry S.embed]
  change (_ ∧ _) ↔ g • key p=key p
  rw [region x,region y,←atX,←atY]
  constructor
  · rintro ⟨a,b⟩
    rw [←natural]
    exact same_old_chambers_give_same_boundary disc K loops S (g • p) (g • q) p q opposite other
      ((reached_sites_move P.liftedEdge (fun h {_ _}=>D.preserves h) g p.val.2).trans a)
      ((reached_sites_move P.liftedEdge (fun h {_ _}=>D.preserves h) g q.val.2).trans b)
  · intro fixed
    have after := moves g (key p) x.2.2
    rw [fixed,joined] at after
    have fixQ : g • key q=key q := (congrArg (fun r=>r.1) after).symm
    exact ⟨congrArg (fun z=>z.val.1) fixed,congrArg (fun z=>z.val.1) fixQ⟩

end
end WellNestedWordProblem.Geometry.Walls.CubicalCenter

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.filled_fresh_pair_stabilizer
#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.filled_fresh_distinct_neighbors_have_distinct_keys
