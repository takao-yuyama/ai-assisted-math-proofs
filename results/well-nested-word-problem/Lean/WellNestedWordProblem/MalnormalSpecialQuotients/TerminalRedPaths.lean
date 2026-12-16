import WellNestedWordProblem.MalnormalSpecialQuotients.AugmentedTerminalFilling
import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotStageRedInclusion
import WellNestedWordProblem.MalnormalSpecialQuotients.ClosedPartPaths

/-! Routes to the red components in the terminal attachment
description read the original red based groups. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical CategoryTheory WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover WellNestedWordProblem.MalnormalSpecialQuotients.ChamberGluing WellNestedWordProblem.MalnormalSpecialQuotients.TerminalGraph
noncomputable section

variable {L V I : Type} [Finite L] [Finite V]
variable {E : L → L → Prop} {X : Local E V} (Z : I → Peripheral X)
variable {D : Finset (Hyperplane X)} {t : Mask X}

def redCellOfStage (x : DoubleDot.Red Z) : Stage Z D t := ⟨.inr x,trivial⟩

omit [Finite L] [Finite V] in
theorem red_cell_of_stage_monotone : Monotone (redCellOfStage (D := D) (t := t) Z) :=
  fun _ _ h => h

def redToStage : FreeGroupoid (DoubleDot.Red Z) ⥤ FreeGroupoid (Stage Z D t) :=
  FreeGroupoid.map (red_cell_of_stage_monotone Z).functor

private abbrev TagFiber (i : I) := {r : DoubleDot.Red Z // r.1 = i}

def redStageFiberIso (i : I) :
    TagFiber Z i ≃o {r : Stage Z D t // peripheralSide Z i r} where
  toEquiv := Equiv.ofBijective (fun x => ⟨redCellOfStage Z x.val,by
    cases x with
    | mk x eq =>
      obtain ⟨j,A⟩ := x
      change j = i at eq
      subst j
      exact ⟨A,rfl⟩⟩) (by
    constructor
    · intro x y eq
      exact Subtype.ext (Sum.inr.inj (congrArg (fun z => z.val.val) eq))
    · rintro ⟨x,⟨A,shape⟩⟩
      exact ⟨⟨⟨i,A⟩,rfl⟩,Subtype.ext (Subtype.ext shape.symm)⟩)
  map_rel_iff' := Iff.rfl

theorem red_tag_closed (i : I) {x y : DoubleDot.Red Z} (h : x ≤ y) :
    x.1 = i ↔ y.1 = i := by
  have same := EndCells.same_red_index Z h
  exact ⟨same.symm.trans,same.trans⟩

local instance instFintypeHyperplane_wNMSQTTerminalRedPaths : Fintype (Hyperplane X) := Fintype.ofFinite _

def terminalToPorts :
    FreeGroupoid (Stage Z Finset.univ t) ≌ TerminalGraph.Large (EndCells.ports Z t) :=
  (terminalEquivalence (t := t) Z).trans (EndCells.attachmentEquivalence Z t)

theorem terminal_red_functor :
    redToStage (D := Finset.univ) (t := t) Z ⋙ (terminalToPorts (t := t) Z).functor =
      TerminalGraph.redIn (EndCells.ports Z t) := by
  let R := (red_cell_of_stage_monotone (D := Finset.univ) (t := t) Z).functor
  let F := (show Monotone (terminal (t := t) Z) from fun a b h => by
    change Cell.Face Z (EndCells.cell Z t _) (EndCells.cell Z t _)
    rwa [terminal_cell,terminal_cell]).functor
  let J := (EndCells.shrink_monotone Z t).functor
  change FreeGroupoid.map R ⋙ (FreeGroupoid.map F ⋙ FreeGroupoid.map J) = _
  rw [←Functor.assoc,←FreeGroupoid.map_comp,←FreeGroupoid.map_comp]
  rfl

private theorem terminal_red_map {x y : FreeGroupoid (DoubleDot.Red Z)} (f : x ⟶ y) :
    ((terminalToPorts (t := t) Z).functor.map ((redToStage Z).map f)) =
      (TerminalGraph.redIn (EndCells.ports Z t)).map f := by
  let eq := terminal_red_functor (t := t) Z
  have read := Functor.congr_hom eq f
  exact read.trans ((congrArg₂ (fun a b => a ≫ (TerminalGraph.redIn (EndCells.ports Z t)).map f ≫ b)
    (eqToHom_refl _ _) (eqToHom_refl _ _)).trans (by simp only [Category.id_comp,Category.comp_id]))

variable (r : FreeGroupoid (Stage Z Finset.univ t))

def terminalLocalAt (i : Index (DoubleDot.Red Z)) : LocalGroup i →* End r :=
  let F := terminalToPorts (t := t) Z
  (F.fullyFaithfulFunctor.mulEquivEnd r).symm.toMonoidHom.comp
    (localAt (EndCells.ports Z t) (F.functor.obj r) i)

theorem terminal_local_unseen (i : Index (DoubleDot.Red Z))
    (unseen : ¬ Frames.Seen r ((redToStage Z).obj (Frames.origin i))) (h : LocalGroup i) :
    terminalLocalAt Z r i h = 1 := by
  let F := terminalToPorts (t := t) Z
  let A := EndCells.ports Z t
  have no : ¬ Frames.Seen (F.functor.obj r) ((TerminalGraph.redIn A).obj (Frames.origin i)) := by
    rintro ⟨path⟩
    exact unseen ⟨F.fullyFaithfulFunctor.preimage path⟩
  change (F.fullyFaithfulFunctor.mulEquivEnd r).symm
    (Frames.value (F.functor.obj r) ((TerminalGraph.redIn A).map h)) = 1
  exact (congrArg (F.fullyFaithfulFunctor.mulEquivEnd r).symm (Frames.value_unseen _ _ no)).trans (map_one _)

set_option maxHeartbeats 1100000 in
theorem terminal_local_seen (i : Index (DoubleDot.Red Z))
    (seen : Frames.Seen r ((redToStage Z).obj (Frames.origin i))) :
    ∃ q : r ⟶ (redToStage Z).obj (Frames.origin i),
      terminalLocalAt Z r i = Frames.basedFunctorMap (redToStage Z) q := by
  let F := terminalToPorts (t := t) Z
  let A := EndCells.ports Z t
  let y := (TerminalGraph.redIn A).obj (Frames.origin i)
  let hit : Frames.Seen (F.functor.obj r) y := ⟨F.functor.map seen.some⟩
  let q := Frames.route (F.functor.obj r) y hit
  let x := (redToStage (D := Finset.univ) (t := t) Z).obj (Frames.origin i)
  let z : r ⟶ x := F.fullyFaithfulFunctor.preimage q
  have read : F.functor.map z = q := F.fullyFaithfulFunctor.map_preimage (X := r) (Y := x) q
  refine ⟨z,?_⟩
  ext h
  apply F.fullyFaithfulFunctor.map_injective
  let S := (TerminalGraph.redIn A).map h
  have out : F.functor.map (terminalLocalAt Z r i h) = Frames.value (F.functor.obj r) S :=
    (F.fullyFaithfulFunctor.mulEquivEnd r).apply_symm_apply _
  have last : F.functor.map (Groupoid.inv z) = Groupoid.inv q :=
    (congrArg F.functor.map (Groupoid.inv_eq_inv z)).trans ((F.functor.map_inv z).trans
      ((Groupoid.inv_eq_inv (F.functor.map z)).symm.trans (congrArg Groupoid.inv read)))
  have middle : F.functor.map ((redToStage Z).map h) = S := terminal_red_map Z h
  have split : F.functor.map (z ≫ (redToStage Z).map h ≫ Groupoid.inv z) =
      q ≫ S ≫ Groupoid.inv q := by
    exact (F.functor.map_comp _ _).trans (congrArg₂ (· ≫ ·) read
      ((F.functor.map_comp _ _).trans (congrArg₂ (· ≫ ·) middle last)))
  exact out.trans ((Frames.value_seen _ S hit hit).trans split.symm)

private def tagStageEquiv (i : I) :
    FreeGroupoid (TagFiber Z i) ≌ FreeGroupoid {x : Stage Z D t // peripheralSide Z i x} :=
  let φ := redStageFiberIso (D := D) (t := t) Z i
  ChamberPaths.twoMaps φ.monotone.functor φ.symm.monotone.functor
    (fun x => le_of_eq (φ.symm_apply_apply x)) (fun y => le_of_eq (φ.apply_symm_apply y))

omit [Finite L] [Finite V] in
private theorem tag_stage_functor (i : I) :
    fromPart (fun x : DoubleDot.Red Z => x.1 = i) ⋙ redToStage (D := D) (t := t) Z =
      (tagStageEquiv (D := D) (t := t) Z i).functor ⋙ fromPart (peripheralSide Z i) := by
  change FreeGroupoid.map (show Monotone (Subtype.val : TagFiber Z i → DoubleDot.Red Z)
    from fun _ _ h => h).functor ⋙ FreeGroupoid.map (red_cell_of_stage_monotone Z).functor =
      FreeGroupoid.map (redStageFiberIso (D := D) (t := t) Z i).monotone.functor ⋙
        FreeGroupoid.map (show Monotone (Subtype.val : {y : Stage Z D t // peripheralSide Z i y} → Stage Z D t)
          from fun _ _ h => h).functor
  rw [←FreeGroupoid.map_comp,←FreeGroupoid.map_comp]
  rfl

def redStageSlice (x : FreeGroupoid (DoubleDot.Red Z))
    (r : FreeGroupoid (Stage Z D t)) (q : r ⟶ (redToStage Z).obj x) :
    Slice (peripheralSide Z x.as.as.1) r :=
  let base := FreeGroupoid.mk (⟨x.as.as,rfl⟩ : TagFiber Z x.as.as.1)
  pointAt _ r ((tagStageEquiv Z x.as.as.1).functor.obj base) q

theorem red_to_stage_based_range (x : FreeGroupoid (DoubleDot.Red Z))
    (r : FreeGroupoid (Stage Z D t)) (q : r ⟶ (redToStage Z).obj x) :
    (Frames.basedFunctorMap (redToStage Z) q).range =
      (basedInclusion (peripheralSide Z x.as.as.1) r (redStageSlice Z x r q)).range := by
  let i := x.as.as.1
  let color (y : DoubleDot.Red Z) := y.1 = i
  let localPart := peripheralSide (D := D) (t := t) Z i
  let T := fromPart color
  let J := redToStage (D := D) (t := t) Z
  let R := tagStageEquiv (D := D) (t := t) Z i
  let S := fromPart localPart
  let base := FreeGroupoid.mk (⟨x.as.as,rfl⟩ : Subtype color)
  have eq := tag_stage_functor (D := D) (t := t) Z i
  have compare (p : End base) : (T ⋙ J).map p = (R.functor ⋙ S).map p := by
    exact (Functor.congr_hom eq p).trans ((congrArg₂ (fun a b => a ≫ (R.functor ⋙ S).map p ≫ b)
      (eqToHom_refl _ _) (eqToHom_refl _ _)).trans (by simp only [Category.id_comp,Category.comp_id]))
  ext h
  constructor
  · rintro ⟨g,read⟩
    obtain ⟨p,hp⟩ := closed_part_lift color (fun {_ _} step => red_tag_closed Z i step) g rfl rfl
    refine ⟨R.functor.map p,?_⟩
    change q ≫ (R.functor ⋙ S).map p ≫ Groupoid.inv q = h
    rw [←compare p]
    exact (congrArg (fun a => q ≫ J.map a ≫ Groupoid.inv q) hp).trans read
  · rintro ⟨g,read⟩
    let p := R.fullyFaithfulFunctor.preimage g
    refine ⟨T.map p,?_⟩
    change q ≫ (T ⋙ J).map p ≫ Groupoid.inv q = h
    rw [compare p]
    exact (congrArg (fun a => q ≫ S.map a ≫ Groupoid.inv q) (R.fullyFaithfulFunctor.map_preimage g)).trans read

end
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage.terminal_red_functor
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage.terminal_local_unseen
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage.terminal_local_seen
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage.red_to_stage_based_range
