import WellNestedWordProblem.CubicalGeometry.FilledRegularFactors
import WellNestedWordProblem.CubicalGeometry.FilledBoundaryReferenceAction

/-! Refined boundaries retain their reference. Their stabilizer
is the old boundary stabilizer with the additional sheet fixed. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.CubicalGeometry.SquarePaths WellNestedWordProblem.CubicalGeometry.WallColoring Relation
open scoped Pointwise
attribute [local instance] Electric.Combing.toGroup
set_option maxHeartbeats 2400000
noncomputable section

variable {G U R Z : Type} [GroupLaw G] {seeds : List (Set G)}
variable (disc : Discrete seeds) (K : Subgroup G) (loops : CubicalOrbitLoops seeds disc K)
local notation "Quo" => (G⧸K)
local notation "V" => (FilledOrbitVertex disc K)
local notation "X" => (V×U)
local notation "XR" => (V×(U×R))
local notation "W" => (FilledWall disc K loops)
local notation "O" => (FilledOrientedWall disc K loops)
local notation "Oriented" => (orientedWallOfFilledGerm disc K loops)
local notation "Side" => (filledDirectedSide disc K loops)
local notation "Old" => (oldFilledSite disc K)

theorem filled_factor_chamber_image {B : Graded V} (P : PartialChamberSheets B U) (p : XR) :
    Old '' reachedSites (P.withConstantFactor R).liftedEdge p = reachedSites P.liftedEdge (Old p) := by
  ext x
  constructor
  · rintro ⟨s,reach,rfl⟩
    exact ((filled_factor_lifted_reach disc K P p s).mp reach).1
  · intro hit
    exact ⟨(x.1,(x.2,p.2.2)),(filled_factor_lifted_reach disc K P p _).mpr ⟨hit,rfl⟩,rfl⟩

def forgetFilledFactorPanel {B : Graded V} (P : PartialChamberSheets B U)
    (label : W→Z) {n : ℕ} (paint : X→Z→Fin n) (j : Fin n)
    (p : FilledColorPanel disc K loops (P.withConstantFactor R) label (filledFactorPaint disc K paint) j) :
    FilledColorPanel disc K loops P label paint j :=
  ⟨(p.val.1,Old p.val.2),p.property.1,fun s h=>p.property.2.1 (s,p.val.2.2.2) ⟨h,rfl⟩,p.property.2.2⟩

def forgetFilledFactorBoundary {B : Graded V} (P : PartialChamberSheets B U)
    (label : W→Z) {n : ℕ} (paint : X→Z→Fin n) (j : Fin n)
    (b : FilledColorBoundary disc K loops (P.withConstantFactor R) label (filledFactorPaint disc K paint) j) :
    FilledColorBoundary disc K loops P label paint j :=
  colorBoundaryOfPanel disc K loops P label paint j
    (forgetFilledFactorPanel disc K loops P label paint j b.property.choose)

theorem forget_factor_boundary_val {B : Graded V} (P : PartialChamberSheets B U)
    (label : W→Z) {n : ℕ} (paint : X→Z→Fin n) (j : Fin n)
    (b : FilledColorBoundary disc K loops (P.withConstantFactor R) label (filledFactorPaint disc K paint) j) :
    (forgetFilledFactorBoundary disc K loops P label paint j b).val=(Old '' b.val.1,b.val.2) := by
  let p := b.property.choose
  have chamber : reachedSites (P.withConstantFactor R).liftedEdge p.val.2=b.val.1 :=
    congrArg Prod.fst b.property.choose_spec
  have orient : Oriented p.val.1=b.val.2 := congrArg Prod.snd b.property.choose_spec
  apply Prod.ext
  · change reachedSites P.liftedEdge (Old p.val.2)=Old '' b.val.1
    rw [←chamber,filled_factor_chamber_image]
  · exact orient

theorem filled_factor_boundary_reference {B : Graded V} {k : ℕ} (P : PartialChamberSheets B U)
    (label : W→Z) (N : Z→Finset Z) (paint : X→Z→Fin (k+1)) (j : Fin (k+1))
    (S : FilledColorCut disc K loops P label N k paint j)
    (b : FilledColorBoundary disc K loops (P.withConstantFactor R) label (filledFactorPaint disc K paint) j) :
    filledBoundaryReference disc K loops (P.withConstantFactor R) label N k (filledFactorPaint disc K paint) j b=
      filledBoundaryReference disc K loops P label N k paint j (forgetFilledFactorBoundary disc K loops P label paint j b) := by
  let p := b.property.choose
  let q := forgetFilledFactorPanel disc K loops P label paint j p
  let b' := forgetFilledFactorBoundary disc K loops P label paint j b
  change filledPanelReference disc K loops (P.withConstantFactor R) label N k (filledFactorPaint disc K paint) j p=
    filledBoundaryReference disc K loops P label N k paint j (colorBoundaryOfPanel disc K loops P label paint j q)
  rw [filled_boundary_reference_of_panel disc K loops S]
  unfold filledPanelReference
  have atB : colorBoundaryOfPanel disc K loops (P.withConstantFactor R) label (filledFactorPaint disc K paint) j p=b :=
    Subtype.ext b.property.choose_spec
  change filledReferenceGerms disc K loops label N (k+1) (k+1) p.val.1
    (filledColorBoundarySupport disc K loops (P.withConstantFactor R) label (filledFactorPaint disc K paint) j
      (colorBoundaryOfPanel disc K loops (P.withConstantFactor R) label (filledFactorPaint disc K paint) j p))
    (paint (Old p.val.2))=
    filledReferenceGerms disc K loops label N (k+1) (k+1) p.val.1
      (filledColorBoundarySupport disc K loops P label paint j b') (paint (Old p.val.2))
  rw [atB]
  congr 1
  unfold filledColorBoundarySupport
  rw [forget_factor_boundary_val,Set.image_image]
  rfl

variable [K.Normal]
local instance instMulActionQuotientSubgroupFilledOrbitVertex_wNCubeRefinedBoundaryFibres : MulAction Quo V := filledOrbitGroupAction disc K
local instance instMulActionQuotientSubgroupElemSetFilledOrbitVertexFilledOrientedWall_wNCubeRefinedBoundaryFibres : MulAction Quo O := filledOrientedWallAction disc K loops

theorem refined_boundary_stabilizer_iff {B : Graded V} {n : ℕ} (P : PartialChamberSheets B U)
    (label : W→Z) (paint : X→Z→Fin n) (j : Fin n)
    (D : FilledPanelDynamics disc K loops P label paint)
    (F : FilledChamberFactor disc K loops P label paint D R) :
    letI := filledPanelSiteAction disc K loops P label paint D
    let D' := filledFactorDynamics disc K loops P label paint D F
    letI := filledPanelSiteAction disc K loops (P.withConstantFactor R) label (filledFactorPaint disc K paint) D'
    letI := filledColorBoundaryAction disc K loops P label paint j D
    letI := filledColorBoundaryAction disc K loops (P.withConstantFactor R) label (filledFactorPaint disc K paint) j D'
    ∀ (g : Quo) (b : FilledColorBoundary disc K loops (P.withConstantFactor R) label (filledFactorPaint disc K paint) j),
      let p := b.property.choose.val.2
      g • b=b ↔ g • forgetFilledFactorBoundary disc K loops P label paint j b=
        forgetFilledFactorBoundary disc K loops P label paint j b ∧ F.lift g (Old p) p.2.2=p.2.2 := by
  let _ := filledPanelSiteAction disc K loops P label paint D
  intro D'
  let _ := filledPanelSiteAction disc K loops (P.withConstantFactor R) label (filledFactorPaint disc K paint) D'
  let _ := filledColorBoundaryAction disc K loops P label paint j D
  let _ := filledColorBoundaryAction disc K loops (P.withConstantFactor R) label (filledFactorPaint disc K paint) j D'
  let _ := sheetSiteAction F.lift F.one F.mul
  intro g b p
  let flat : X×R ≃ XR :=
    { toFun := fun w=>(w.1.1,(w.1.2,w.2))
      invFun := fun w=>(Old w,w.2.2)
      left_inv _ := rfl
      right_inv _ := rfl }
  let cv := reachedSites (constantFactorEdges (U:=R) P.liftedEdge) (Old p,p.2.2)
  have natural (A : Set (X×R)) : flat '' (g • A)=g • (flat '' A) := by
    ext w
    constructor
    · rintro ⟨_,⟨a,here,rfl⟩,rfl⟩
      exact ⟨flat a,⟨a,here,rfl⟩,rfl⟩
    · rintro ⟨_,⟨a,here,rfl⟩,rfl⟩
      exact ⟨g • a,⟨a,here,rfl⟩,rfl⟩
  have ran : flat '' cv=b.val.1 := by
    have known : reachedSites (P.withConstantFactor R).liftedEdge p=b.val.1 :=
      congrArg Prod.fst b.property.choose_spec
    rw [←known]
    ext w
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact (filled_factor_lifted_reach disc K P p (flat a)).mpr
        ((constant_factor_reach_iff P.liftedEdge (Old p,p.2.2) a).mp ha)
    · intro atW
      refine ⟨flat.symm w,?_,flat.apply_symm_apply w⟩
      exact (constant_factor_reach_iff P.liftedEdge (Old p,p.2.2) (flat.symm w)).mpr
        ((filled_factor_lifted_reach disc K P p w).mp atW)
  have groupCV : g • b.val.1=b.val.1 ↔ g • cv=cv := by
    rw [←ran,←natural]
    exact (Set.image_injective.mpr flat.injective).eq_iff
  let old := forgetFilledFactorBoundary disc K loops P label paint j b
  have ch : old.val.1=reachedSites P.liftedEdge (Old p) := rfl
  have o : old.val.2=b.val.2 := congrArg Prod.snd (forget_factor_boundary_val disc K loops P label paint j b)
  have step := stabilizer_constant_factor_component P.liftedEdge F.lift
    (fun _ _ _=>rfl) (fun h _ _ e=>F.constant h e) g (Old p,p.2.2)
  have oldComponent :
      (g • b.val.1=b.val.1) ↔ (g • old.val.1=old.val.1) ∧ F.lift g (Old p) p.2.2=p.2.2 := by
    rw [groupCV,ch]
    exact step
  change g • b=b ↔ g • old=old ∧ _
  constructor
  · intro fixed
    have val : g • b.val=b.val := congrArg (fun a=>a.val) fixed
    obtain ⟨fixCh,fixExtra⟩ := oldComponent.mp (congrArg Prod.fst val)
    have fixWall : g • old.val.2=old.val.2 := o.symm ▸ congrArg Prod.snd val
    exact ⟨Subtype.ext (Prod.ext fixCh fixWall),fixExtra⟩
  · rintro ⟨fixed,extra⟩
    have val : g • old.val=old.val := congrArg (fun a=>a.val) fixed
    have fixCh := oldComponent.mpr ⟨congrArg Prod.fst val,extra⟩
    have fixWall : g • b.val.2=b.val.2 := o ▸ congrArg Prod.snd val
    exact Subtype.ext (Prod.ext fixCh fixWall)

end
end WellNestedWordProblem.Geometry.Walls.CubicalCenter

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.filled_factor_boundary_reference
#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.refined_boundary_stabilizer_iff
