import WellNestedWordProblem.CubicalGeometry.FilledBoundaryAcylindricity
import WellNestedWordProblem.CubicalGeometry.SheetComponentOrbits
import WellNestedWordProblem.MalnormalSpecialQuotients.EquivariantFiniteFibers

/-! The unglued panels of a selected colour form finitely many
orbits. Each panel has an actual crossing germ and a sheet at its
source, so the action preserves the missing match. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.CubicalGeometry.SquarePaths WellNestedWordProblem.MalnormalSpecialQuotients Relation
open scoped Pointwise
attribute [local instance] Electric.Combing.toGroup
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
noncomputable section

variable {G U : Type} [GroupLaw G] {seeds : List (Set G)}
variable (disc : Discrete seeds) (K : Subgroup G) [K.Normal] (loops : CubicalOrbitLoops seeds disc K)

local notation "Q" => (G⧸K)
local notation "V" => (FilledOrbitVertex disc K)
local notation "Gem" => (FilledOrbitGerm disc K)
local notation "Src" => (filledGermSource disc K)
local notation "Dst" => (filledGermTarget disc K)
local notation "W" => (FilledWall disc K loops)
local notation "Wall" => (filledWallOfGerm disc K loops)
local notation "H" => (filledOrbitGraph disc K loops)
local instance instMulActionQuotientSubgroupFilledOrbitVertex_wNCubeFilledBoundaryPanels : MulAction Q V := filledOrbitGroupAction disc K
local instance instMulActionQuotientSubgroupFilledOrbitGerm_wNCubeFilledBoundaryPanels : MulAction Q Gem := filledGermGroupAction disc K
local instance instMulActionQuotientSubgroupFilledWall_wNCubeFilledBoundaryPanels : MulAction Q W := filledWallAction disc K loops

abbrev FilledColorPanel {B : Graded V} {Z : Type} {n : ℕ} (P : PartialChamberSheets B U) (label : W→Z)
    (paint : (V×U)→Z→Fin n) (j : Fin n) : Type :=
  {p : Gem×(V×U) //
    Src p.1=p.2.1 ∧ (∀ t : U,¬P.edge p.2.1 (Dst p.1) p.2.2 t) ∧ paint p.2 (label (Wall p.1))=j}

structure FilledPanelDynamics {B : Graded V} {Z : Type} {n : ℕ}
    (P : PartialChamberSheets B U) (label : W→Z) (paint : (V×U)→Z→Fin n) where
  perm : Q→V→Equiv.Perm U
  one : ∀ x,perm 1 x=1
  mul : ∀ (g h : Q) (x : V),perm (g*h) x=perm g (h • x)*perm h x
  edgeGraph : B.edge=(H).Adj
  preserves : ∀ (g : Q) {x y : V×U},P.liftedEdge x y →
    P.liftedEdge (g • x.1,perm g x.1 x.2) (g • y.1,perm g y.1 y.2)
  color : ∀ (g : Q) (x : V×U) (e : Gem),Src e=x.1 →
    paint (g • x.1,perm g x.1 x.2) (label (Wall (g • e)))=paint x (label (Wall e))


omit [K.Normal] in
theorem filled_color_panel_missing {B : Graded V} {Z : Type} {n : ℕ}
    (P : PartialChamberSheets B U) (label : W→Z) (paint : (V×U)→Z→Fin n) (j : Fin n)
    (p : FilledColorPanel disc K loops P label paint j) :
    filledBankCrossingMissing disc K loops P p.val.1 p.val.2 := by
  exact ⟨p.val.1,p.property.1,rfl,p.property.2.1⟩

@[instance_reducible] def filledPanelSiteAction {B : Graded V} {Z : Type} {n : ℕ}
    (P : PartialChamberSheets B U) (label : W→Z) (paint : (V×U)→Z→Fin n)
    (dyn : FilledPanelDynamics disc K loops P label paint) : MulAction Q (V×U) :=
  sheetSiteAction dyn.perm dyn.one dyn.mul

private theorem filled_colour_panel_moves {B : Graded V} {Z : Type} {n : ℕ}
    (P : PartialChamberSheets B U) (label : W→Z) (paint : (V×U)→Z→Fin n) (j : Fin n)
    (dyn : FilledPanelDynamics disc K loops P label paint)
    (p : FilledColorPanel disc K loops P label paint j) (g : Q) :
    let x : V×U := (g • p.val.2.1,dyn.perm g p.val.2.1 p.val.2.2)
    Src (g • p.val.1)=x.1 ∧
    (∀ t : U,¬P.edge x.1 (Dst (g • p.val.1)) x.2 t) ∧
    paint x (label (Wall (g • p.val.1)))=j := by
  let _ := sheetSiteAction dyn.perm dyn.one dyn.mul
  intro x
  have source : Src (g • p.val.1)=x.1 := by
    change Src (g • p.val.1)=g • p.val.2.1
    rw [filled_germ_source_moves,p.property.1]
  refine ⟨source,?_,(dyn.color g _ _ p.property.1).trans p.property.2.2⟩
  intro t matched
  let y : V×U := (Dst (g • p.val.1),t)
  have adj : B.edge x.1 y.1 := by
    rw [dyn.edgeGraph,←source]
    exact filled_germ_is_adjacent disc K (g • p.val.1)
  have back : P.liftedEdge (g⁻¹ • (g • p.val.2)) (g⁻¹ • y) :=
    dyn.preserves g⁻¹ (show P.liftedEdge (g • p.val.2) y from ⟨adj,matched⟩)
  rw [inv_smul_smul] at back
  have tip : (g⁻¹ • y).1=Dst p.val.1 := by
    change g⁻¹ • Dst (g • p.val.1)=Dst p.val.1
    rw [filled_germ_target_moves,inv_smul_smul]
  exact p.property.2.1 _ (tip ▸ back.2)

@[instance_reducible] def filledColorPanelAction {B : Graded V} {Z : Type} {n : ℕ}
    (P : PartialChamberSheets B U) (label : W→Z) (paint : (V×U)→Z→Fin n) (j : Fin n)
    (dyn : FilledPanelDynamics disc K loops P label paint) :
    MulAction Q (FilledColorPanel disc K loops P label paint j) :=
  let _ := sheetSiteAction dyn.perm dyn.one dyn.mul
  { smul := fun g p=>⟨(g • p.val.1,g • p.val.2),
      filled_colour_panel_moves disc K loops P label paint j dyn p g⟩,
    one_smul := fun p=>Subtype.ext (Prod.ext (one_smul Q p.val.1) (one_smul Q p.val.2)),
    mul_smul := fun g h p=>Subtype.ext (Prod.ext (mul_smul g h p.val.1) (mul_smul g h p.val.2)) }

theorem filled_color_panels_have_orbit_bank [Finite U] {B : Graded V} {Z : Type} {n : ℕ}
    (P : PartialChamberSheets B U) (label : W→Z) (paint : (V×U)→Z→Fin n) (j : Fin n)
    (D : FilledPanelDynamics disc K loops P label paint) (L : LocalFamily seeds) :
    letI := filledColorPanelAction disc K loops P label paint j D
    HasOrbitBank (⊤ : Subgroup Q) (Set.univ : Set (FilledColorPanel disc K loops P label paint j)) := by
  let _ := filledColorPanelAction disc K loops P label paint j D
  let p (f : FilledColorPanel disc K loops P label paint j) := f.val.1
  refine MalnormalSpecialQuotients.equivariant_finite_fibers_orbit_bank (filled_germs_have_finite_orbit_bank disc K L) p
    (fun _ _=>rfl) ?_
  intro e
  apply Finite.of_injective (fun f : {f // p f=e}=>f.val.val.2.2)
  rintro ⟨⟨⟨a,x⟩,ha⟩,hA⟩ ⟨⟨⟨b,y⟩,hb⟩,hB⟩ same
  have first : a=b := hA.trans hB.symm
  have second : x.1=y.1 := ha.1.symm.trans ((congrArg Src first).trans hb.1)
  exact Subtype.ext (Subtype.ext (Prod.ext first (Prod.ext second same)))

end
end WellNestedWordProblem.Geometry.Walls.CubicalCenter

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.filled_color_panels_have_orbit_bank
