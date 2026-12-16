import WellNestedWordProblem.CubicalGeometry.SynchronizedFilledPairing
import WellNestedWordProblem.MalnormalSpecialQuotients.FiniteIndexModels

/-! An old chamber and its regular refinement have the same
developed support. The refined chamber group is precisely the
transported normal cover kernel of the old chamber group. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.CubicalGeometry.SquarePaths WellNestedWordProblem.CubicalGeometry.Gluing WellNestedWordProblem.MalnormalSpecialQuotients WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling Relation
open scoped Pointwise
attribute [local instance] Electric.Combing.toGroup
set_option maxHeartbeats 1700000
noncomputable section

variable {G U R Z : Type} [GroupLaw G] {seeds : List (Set G)}
variable (disc : Discrete seeds) (K : Subgroup G) [K.Normal] (loops : CubicalOrbitLoops seeds disc K)
local notation "Quo" => (G⧸K)
local notation "V" => (FilledOrbitVertex disc K)
local notation "W" => (FilledWall disc K loops)
local instance instMulActionQuotientSubgroupFilledOrbitVertex_wNCubeRegularFactorModels : MulAction Quo V := filledOrbitGroupAction disc K

private theorem stable_of_reaches_iff {A X : Type} [Group A] [MulAction A X]
    (r : X→X→Prop) (moves : ∀ (g : A) {x y},r x y → r (g • x) (g • y))
    (inverse : ∀ {x y},r x y → r y x) (x : X) (g : A) :
    (g • reachedSites r x=reachedSites r x) ↔ ReflTransGen r x (g • x) := by
  constructor
  · intro eq
    have atX : x∈reachedSites r x := ReflTransGen.refl
    have found : g • x∈g • reachedSites r x := Set.smul_mem_smul_set atX
    rw [eq] at found
    exact found
  · intro path
    rw [←reached_sites_move r (fun h {_ _}=>moves h)]
    exact (reached_sites_eq_of_reach r (fun {_ _}=>inverse) path).symm

theorem filled_factor_chamber_stabilizers {B : Graded V} {n : ℕ} (P : PartialChamberSheets B U)
    (label : W→Z) (paint : (V×U)→Z→Fin n) (D : FilledPanelDynamics disc K loops P label paint)
    (F : FilledChamberFactor disc K loops P label paint D R) :
    letI := filledPanelSiteAction disc K loops P label paint D
    letI := filledPanelSiteAction disc K loops (P.withConstantFactor R) label (filledFactorPaint disc K paint)
      (filledFactorDynamics disc K loops P label paint D F)
    ∀ (g : Quo) (x : V×(U×R)),
      (g • reachedSites (P.withConstantFactor R).liftedEdge x=reachedSites (P.withConstantFactor R).liftedEdge x) ↔
      (g • reachedSites P.liftedEdge (oldFilledSite disc K x)=reachedSites P.liftedEdge (oldFilledSite disc K x)) ∧
        F.lift g (oldFilledSite disc K x) x.2.2=x.2.2 := by
  let _ := filledPanelSiteAction disc K loops P label paint D
  let D' := filledFactorDynamics disc K loops P label paint D F
  let _ := filledPanelSiteAction disc K loops (P.withConstantFactor R) label (filledFactorPaint disc K paint) D'
  intro g x
  rw [stable_of_reaches_iff _ (fun a {_ _}=>D'.preserves a) (fun {_ _}=> (P.withConstantFactor R).lifted_edge_symm),
    filled_factor_lifted_reach disc K P,stable_of_reaches_iff _ (fun a {_ _}=>D.preserves a) (fun {_ _}=>P.lifted_edge_symm)]
  change (_ ∧ x.2.2=F.lift g (oldFilledSite disc K x) x.2.2) ↔ _
  exact and_congr_right (fun _=>eq_comm)

theorem filled_regular_factor_chamber_models {B : Graded V} {n : ℕ} (P : PartialChamberSheets B U)
    (label : W→Z) (paint : (V×U)→Z→Fin n) (D : FilledPanelDynamics disc K loops P label paint)
    (F : FilledChamberFactor disc K loops P label paint D R) :
    letI := filledPanelSiteAction disc K loops P label paint D
    letI := sheetRegionAction P.liftedEdge (fun h {_ _}=>D.preserves h)
    letI := filledPanelSiteAction disc K loops (P.withConstantFactor R) label (filledFactorPaint disc K paint)
      (filledFactorDynamics disc K loops P label paint D F)
    ∀ J : ∀ c : Orbit Quo (SheetRegions P.liftedEdge),FiniteIndexNormalSubgroup (MulAction.stabilizer Quo c.out),
      (∀ (g : Quo) x s,F.lift g x s=s ↔ vertexCocycle Quo g (sheetRegion P.liftedEdge x)∈
        (J (vertexClass Quo (sheetRegion P.liftedEdge x))).toSubgroup) →
      (∀ c : SheetRegions P.liftedEdge,VirtualFiniteSpecialModel (MulAction.stabilizer Quo c)) →
      ∀ x : V×(U×R),VirtualFiniteSpecialModel
        (MulAction.stabilizer Quo (reachedSites (P.withConstantFactor R).liftedEdge x)) := by
  let _ := filledPanelSiteAction disc K loops P label paint D
  let _ := sheetRegionAction P.liftedEdge (fun h {_ _}=>D.preserves h)
  let _ := filledPanelSiteAction disc K loops (P.withConstantFactor R) label (filledFactorPaint disc K paint)
    (filledFactorDynamics disc K loops P label paint D F)
  intro J exact_ special x
  let u := oldFilledSite disc K x
  let c := sheetRegion P.liftedEdge u
  have groupEq : MulAction.stabilizer Quo (reachedSites (P.withConstantFactor R).liftedEdge x)=
      ambientCoverKernel Quo J c := by
    ext g
    change (g • reachedSites (P.withConstantFactor R).liftedEdge x=reachedSites (P.withConstantFactor R).liftedEdge x) ↔ _
    rw [filled_factor_chamber_stabilizers disc K loops P label paint D F,exact_]
    constructor
    · rintro ⟨sustains,mem⟩
      have eq : g • c=c := Subtype.ext sustains
      exact (mem_ambient_cover_kernel Quo J c g eq).mpr mem
    · intro mem
      have eq : g • c=c := ambient_cover_kernel_le Quo J c mem
      exact ⟨congrArg (fun q : SheetRegions P.liftedEdge=>q.val) eq,
        (mem_ambient_cover_kernel Quo J c g eq).mp mem⟩
  rw [groupEq]
  let H := (coverKernelAt Quo J c).toSubgroup
  have model : VirtualFiniteSpecialModel H := virtual_model_subgroup (special c) H
  exact model_transport (H.equivMapOfInjective (MulAction.stabilizer Quo c).subtype Subtype.val_injective) model

end
end WellNestedWordProblem.Geometry.Walls.CubicalCenter

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.filled_regular_factor_chamber_models
