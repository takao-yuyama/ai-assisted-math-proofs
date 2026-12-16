import WellNestedWordProblem.MalnormalSpecialQuotients.ActualCommonRedSlice
import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotStageRedInclusion
import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotStageAmbientFaithful

/-! Moving into a child stage preserves both the ambient based
image of a side component and the routes of its red faces. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical CategoryTheory WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover WellNestedWordProblem.MalnormalSpecialQuotients.ChamberGluing
noncomputable section

variable {L V I : Type} {E : L → L → Prop} {X : Local E V}
variable (Z : I → Peripheral X) {o : V}
variable {D : Finset (Hyperplane X)} {t : Mask X} {a : Hyperplane X}
variable (fresh : a ∉ D) (j : ZMod 2)
local instance instDecidableEqHyperplane_wNMSQTDoubleDotSideRedTransport : DecidableEq (Hyperplane X) := Classical.decEq _

private abbrev Child := Stage Z (insert a D) (Function.update t a j)
private abbrev Side := {v : Stage Z D t // side Z a j v}

private def prevSideEquiv :
    FreeGroupoid (Side (D := D) (t := t) (a := a) Z j) ≌
      FreeGroupoid (Child (D := D) (t := t) (a := a) Z j) :=
  let ψ := (childStageOrderIso (t := t) Z fresh j).symm
  ChamberPaths.twoMaps ψ.monotone.functor ψ.symm.monotone.functor
    (fun x => le_of_eq (ψ.symm_apply_apply x)) (fun y => le_of_eq (ψ.apply_symm_apply y))

private abbrev sideBase (x : Side (D := D) (t := t) (a := a) Z j) :=
  (childStageOrderIso (t := t) Z fresh j).symm x

private theorem side_ambient_cell
    (x : Side (D := D) (t := t) (a := a) Z j) :
    uncutCell Z x.val = uncutCell Z (sideBase Z fresh j x) := by
  apply Subtype.ext
  rw [uncut_cell_value,uncut_cell_value]
  rfl

private abbrev useSide : Side (D := D) (t := t) (a := a) Z j ⥤ Stage Z D t :=
  (show Monotone (Subtype.val : Side (D := D) (t := t) (a := a) Z j → Stage Z D t)
    from fun _ _ h => h).functor

private abbrev enterChild := (childStageOrderIso (t := t) Z fresh j).symm.monotone.functor

private abbrev forgetChild :=
  (uncut_cell_monotone (D := insert a D) (t := Function.update t a j) Z).functor

private def sideRouteComparison :
    (prevSideEquiv Z fresh j).functor ⋙ stageAmbientFunctor (D := insert a D)
      (t := Function.update t a j) Z ≅
      fromPart (side (D := D) (t := t) Z a j) ⋙ stageAmbientFunctor Z :=
  ChamberPaths.orderCompositionIso (useSide Z j) (uncut_cell_monotone Z).functor
    (enterChild Z fresh j) (forgetChild Z j)
    (fun x => le_of_eq (side_ambient_cell Z fresh j x).symm)

private theorem side_route_comparison_inv (x : Side (D := D) (t := t) (a := a) Z j) :
    (sideRouteComparison Z fresh j).inv.app (FreeGroupoid.mk x) =
      eqToHom (congrArg FreeGroupoid.mk (side_ambient_cell Z fresh j x)) := by
  have hom := ChamberPaths.order_composition_hom_at_eq (useSide Z j) (uncut_cell_monotone Z).functor
    (enterChild Z fresh j) (forgetChild Z j) (fun x => le_of_eq (side_ambient_cell Z fresh j x).symm)
    x (side_ambient_cell Z fresh j x).symm
  have iso : (sideRouteComparison Z fresh j).app (FreeGroupoid.mk x) =
      eqToIso (congrArg FreeGroupoid.mk (side_ambient_cell Z fresh j x).symm) :=
    Iso.ext hom
  have inv_ := congrArg Iso.inv iso
  exact inv_

variable (root : FreeGroupoid (Stage Z D t))
variable (start : AugmentedFoot Z (X := X) (o,0) ⟶ (stageAmbientFunctor Z).obj root)

def childStageRoot (u : Slice (side (D := D) (t := t) Z a j) root) :
    FreeGroupoid (Child (D := D) (t := t) (a := a) Z j) :=
  (prevSideEquiv Z fresh j).functor.obj (localBase (side Z a j) root u)

def childStageRoute (u : Slice (side (D := D) (t := t) Z a j) root) :
    AugmentedFoot Z (X := X) (o,0) ⟶ (stageAmbientFunctor Z).obj (childStageRoot Z fresh j root u) :=
  (start ≫ (stageAmbientFunctor Z).map u.val.route) ≫
    (sideRouteComparison Z fresh j).inv.app (localBase (side Z a j) root u)

include fresh in
set_option maxHeartbeats 1200000 in
theorem side_stage_transports_red
    (u : Slice (side Z a j) root) :
    let child := childStageRoot Z fresh j root u
    let route := childStageRoute Z fresh j root start u
    (stageDeckHom Z child route).range =
        (basedInclusion (side Z a j) root u).range.map (stageDeckHom Z root start) ∧
      ∀ (i : I) (w : Slice (side Z a j) root),
        inPart (side Z a j) root u = inPart (side Z a j) root w →
        peripheralSide Z i w.val.face →
        ∃ x : Slice (peripheralSide Z i) child,
          (redStageAmbientLift Z i child route x).val = ambientSiteFromStage Z root start w.val := by
  let S := fromPart (side (D := D) (t := t) Z a j)
  let J := stageAmbientFunctor (D := D) (t := t) Z
  let F := stageAmbientFunctor (D := insert a D) (t := Function.update t a j) Z
  let R := prevSideEquiv (t := t) Z fresh j
  let σ := sideRouteComparison (t := t) Z fresh j
  let base := localBase (side Z a j) root u
  let child := R.functor.obj base
  let route := (start ≫ J.map u.val.route) ≫ σ.inv.app base
  change (stageDeckHom Z child route).range = _ ∧ _
  refine ⟨?_,?_⟩
  · have same := Frames.based_range_comparison R F S J σ (x := base) u.val.route start
    have read := congrArg (fun H => H.map (projectedDeckEquiv Z).toMonoidHom) same.symm
    change ((projectedDeckEquiv Z).toMonoidHom.comp (Frames.basedFunctorMap F route)).range =
      (Frames.basedFunctorMap S (x := base) u.val.route).range.map
        ((projectedDeckEquiv Z).toMonoidHom.comp (Frames.basedFunctorMap J start))
    exact (MonoidHom.range_comp _ _).trans (read.trans (Subgroup.map_map _ _ _))
  · intro i w connected red
    obtain ⟨q,read⟩ := (component_iff (side Z a j) root).mp connected
    let stop := localBase (side Z a j) root w
    let y := projected (side Z a j) root w
    let face := sideBase Z fresh j y
    let x : Slice (peripheralSide Z i) child :=
      ⟨⟨face,R.functor.map q⟩,red⟩
    refine ⟨x,(red_stage_ambient_read Z i child route x).trans ?_⟩
    have read_ambient :
        (start ≫ J.map u.val.route) ≫ (S ⋙ J).map q = start ≫ J.map w.val.route := by
      have read' := congrArg (fun r => start ≫ J.map r) read
      exact (Category.assoc ..).trans (by
        exact (congrArg (start ≫ ·) (J.map_comp u.val.route (S.map q))).symm.trans read')
    have transported := Frames.compare_reached_route R.functor F S J σ (x := base) (y := stop)
      (start ≫ J.map u.val.route) (start ≫ J.map w.val.route) q read_ambient
    have cast_read := side_route_comparison_inv Z fresh j y
    have route_eq : route ≫ F.map (R.functor.map q) =
        (start ≫ J.map w.val.route) ≫ eqToHom (congrArg FreeGroupoid.mk (side_ambient_cell Z fresh j y)) :=
      transported.trans (congrArg ((start ≫ J.map w.val.route) ≫ ·) cast_read)
    exact (congrArg (Site.mk (uncutCell Z face)) route_eq).trans
      (site_with_face_equality (ambientSiteFromStage Z root start w.val) (side_ambient_cell Z fresh j y))

def parentStageCell (x : Child (D := D) (t := t) (a := a) Z j) :
    Side (D := D) (t := t) (a := a) Z j :=
  childStageOrderIso Z fresh j x

def parentStageRoot (y : FreeGroupoid (Child (D := D) (t := t) (a := a) Z j)) :
    FreeGroupoid (Stage Z D t) :=
  FreeGroupoid.mk (parentStageCell Z fresh j y.as.as).val

def parentStageSlice (y : FreeGroupoid (Child (D := D) (t := t) (a := a) Z j)) :
    Slice (side Z a j) (parentStageRoot Z fresh j y) :=
  ⟨⟨(parentStageCell Z fresh j y.as.as).val,𝟙 _⟩,(parentStageCell Z fresh j y.as.as).property⟩

theorem parent_child_root (y : FreeGroupoid (Child (D := D) (t := t) (a := a) Z j)) :
    childStageRoot Z fresh j (parentStageRoot Z fresh j y) (parentStageSlice Z fresh j y) = y := rfl

def parentStageRoute (y : FreeGroupoid (Child (D := D) (t := t) (a := a) Z j))
    (r : AugmentedFoot Z (X := X) (o,0) ⟶ (stageAmbientFunctor Z).obj y) :
    AugmentedFoot Z (X := X) (o,0) ⟶ (stageAmbientFunctor Z).obj (parentStageRoot Z fresh j y) :=
  r ≫ (sideRouteComparison Z fresh j).hom.app (FreeGroupoid.mk (parentStageCell Z fresh j y.as.as))

theorem parent_child_route (y : FreeGroupoid (Child (D := D) (t := t) (a := a) Z j))
    (r : AugmentedFoot Z (X := X) (o,0) ⟶ (stageAmbientFunctor Z).obj y) :
    childStageRoute Z fresh j (parentStageRoot Z fresh j y) (parentStageRoute Z fresh j y r)
      (parentStageSlice Z fresh j y) = r := by
  let σ := sideRouteComparison (t := t) Z fresh j
  let x := FreeGroupoid.mk (parentStageCell Z fresh j y.as.as)
  let J := stageAmbientFunctor (D := D) (t := t) Z
  let q : AugmentedFoot Z (X := X) (o,0) ⟶ ((prevSideEquiv Z fresh j).functor ⋙
      stageAmbientFunctor (D := insert a D) (t := Function.update t a j) Z).obj x := r
  change ((q ≫ σ.hom.app x) ≫ J.map (𝟙 ((fromPart (side Z a j)).obj x))) ≫ σ.inv.app x = q
  have expand := congrArg (fun f : End (J.obj ((fromPart (side Z a j)).obj x)) =>
    ((q ≫ σ.hom.app x) ≫ f) ≫ σ.inv.app x) (J.map_id ((fromPart (side Z a j)).obj x))
  have remove_id := congrArg (· ≫ σ.inv.app x) (Category.comp_id (q ≫ σ.hom.app x))
  exact expand.trans (remove_id.trans ((Category.assoc ..).trans
    ((congrArg (q ≫ ·) (σ.app x).hom_inv_id).trans (Category.comp_id q))))

end
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage.side_stage_transports_red
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage.parent_child_route
