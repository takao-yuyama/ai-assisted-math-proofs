import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotStageAmbientFaithful

/-! The actual side stabilizers project to the based images of the
next parity stages, with the route determined by the lifted side. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover

open CategoryTheory WellNestedWordProblem.MalnormalSpecialQuotients.CutGraph
noncomputable section

variable {C : Type} [Preorder C] (root : FreeGroupoid C) (P Q : C → Prop)
local instance instMulActionEndFreeGroupoidCutNode_wNMSQTDoubleDotSideStabilizerTransport : MulAction (End root) (CutNode root P Q) := deckAction root P Q

theorem left_stabilizer_range (u : Slice P root) :
    cutStabilizer root P Q (.left (inPart P root u)) = (basedInclusion P root u).range := by
  ext g
  change Point.left (movePart root P g (inPart P root u)) = Point.left (inPart P root u) ↔ _
  exact ⟨fun h => (fixes_part P root g u).mp (Point.left.inj h),
    fun h => congrArg Point.left ((fixes_part P root g u).mpr h)⟩

theorem right_stabilizer_range (u : Slice Q root) :
    cutStabilizer root P Q (.right (inPart Q root u)) = (basedInclusion Q root u).range := by
  ext g
  change Point.right (movePart root Q g (inPart Q root u)) = Point.right (inPart Q root u) ↔ _
  exact ⟨fun h => (fixes_part Q root g u).mp (Point.right.inj h),
    fun h => congrArg Point.right ((fixes_part Q root g u).mpr h)⟩

end
end WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover

namespace WellNestedWordProblem.MalnormalSpecialQuotients.Frames

open CategoryTheory

def inverseComparison {A B C : Type} [Category A] [Category B] [Category C]
    (R : A ≌ B) (F : A ⥤ C) (G : B ⥤ C) (eq : R.inverse ⋙ F = G) :
    R.functor ⋙ G ≅ F :=
  Functor.isoWhiskerLeft R.functor (eqToIso eq.symm) ≪≫
    (Functor.associator R.functor R.inverse F).symm ≪≫
    Functor.isoWhiskerRight R.unitIso.symm F ≪≫ Functor.leftUnitor F

end WellNestedWordProblem.MalnormalSpecialQuotients.Frames

namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical CategoryTheory WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover WellNestedWordProblem.MalnormalSpecialQuotients.ChamberGluing
noncomputable section

variable {L V I : Type} {E : L → L → Prop} {X : Local E V}
variable (Z : I → Peripheral X) {o : V}
variable {D : Finset (Hyperplane X)} {t : Mask X} {a : Hyperplane X}
local instance instDecidableEqHyperplane_wNMSQTDoubleDotSideStabilizerTransport : DecidableEq (Hyperplane X) := Classical.decEq _

set_option maxHeartbeats 1200000 in
theorem side_image_projects (fresh : a ∉ D) (v : ZMod 2)
    (root : FreeGroupoid (Stage Z D t))
    (start : AugmentedFoot Z (X := X) (o,0) ⟶ (stageAmbientFunctor Z).obj root)
    (u : Slice (side Z a v) root) :
    ∃ (r : FreeGroupoid (Stage Z (insert a D) (Function.update t a v)))
      (route : AugmentedFoot Z (X := X) (o,0) ⟶ (stageAmbientFunctor Z).obj r),
      (stageDeckHom Z r route).range =
        (basedInclusion (side Z a v) root u).range.map (stageDeckHom Z root start) := by
  let φ := childStageOrderIso (t := t) Z fresh v
  let R := ChamberPaths.twoMaps φ.symm.monotone.functor φ.monotone.functor
    (fun x => le_of_eq (φ.apply_symm_apply x)) (fun y => le_of_eq (φ.symm_apply_apply y))
  let S := fromPart (side (D := D) (t := t) Z a v)
  let J := stageAmbientFunctor (D := D) (t := t) Z
  let F := stageAmbientFunctor (D := insert a D) (t := Function.update t a v) Z
  have eq : R.inverse ⋙ (S ⋙ J) = F := by
    rw [←Functor.assoc]
    exact child_ambient_functor (t := t) Z fresh v
  let σ := Frames.inverseComparison R (S ⋙ J) F eq
  let base := localBase (side Z a v) root u
  let route := (start ≫ J.map u.val.route) ≫ σ.inv.app base
  refine ⟨R.functor.obj base,route,?_⟩
  have same := Frames.based_range_comparison R F S J σ (x := base) u.val.route start
  have projected := congrArg (fun H => H.map (projectedDeckEquiv Z).toMonoidHom) same.symm
  change ((projectedDeckEquiv Z).toMonoidHom.comp (Frames.basedFunctorMap F route)).range =
    (Frames.basedFunctorMap S (x := base) u.val.route).range.map
      ((projectedDeckEquiv Z).toMonoidHom.comp (Frames.basedFunctorMap J start))
  exact (MonoidHom.range_comp _ _).trans (projected.trans (Subgroup.map_map _ _ _))

end
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage.side_image_projects
