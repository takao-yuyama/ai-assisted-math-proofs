import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotFaithfulChild
import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotCommonStabilizerTransport

/-! Faithful common inclusions at each cut imply that every
stage maps injectively into the original augmented groupoid. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical CategoryTheory WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover WellNestedWordProblem.MalnormalSpecialQuotients.ChamberGluing
noncomputable section

variable {L V I : Type} {E : L → L → Prop} {X : Local E V} (Z : I → Peripheral X)
variable {o : V} {D : Finset (Hyperplane X)} {t : Mask X} {a : Hyperplane X}
local instance instDecidableEqHyperplane_wNMSQTDoubleDotStageAmbientFaithful : DecidableEq (Hyperplane X) := Classical.decEq _

/-- The strictly commutative inclusion of the next stage as a
side of the current binary cut. -/
def childStageFunctor (fresh : a ∉ D) (v : ZMod 2) :
    FreeGroupoid (Stage Z (insert a D) (Function.update t a v)) ⥤ FreeGroupoid (Stage Z D t) :=
  FreeGroupoid.map (childStageOrderIso Z fresh v).monotone.functor ⋙ fromPart (side Z a v)

theorem child_ambient_functor (fresh : a ∉ D) (v : ZMod 2) :
    childStageFunctor (t := t) Z fresh v ⋙ stageAmbientFunctor Z =
      stageAmbientFunctor (D := insert a D) (t := Function.update t a v) Z := by
  let F := (childStageOrderIso (t := t) Z fresh v).monotone.functor
  let V : {x : Stage Z D t // side Z a v x} ⥤ Stage Z D t :=
    (show Monotone (Subtype.val : {x : Stage Z D t // side Z a v x} → _) from fun _ _ h => h).functor
  let J := (uncut_cell_monotone (D := D) (t := t) Z).functor
  let J' := (uncut_cell_monotone (D := insert a D) (t := Function.update t a v) Z).functor
  have objects (c : Stage Z (insert a D) (Function.update t a v)) :
      (F ⋙ V ⋙ J).obj c = J'.obj c := by
    apply Subtype.ext
    change (uncutCell Z ((childStageOrderIso Z fresh v) c).val).val = (uncutCell Z c).val
    rw [uncut_cell_value,uncut_cell_value]
    rfl
  have eq : F ⋙ V ⋙ J = J' := CategoryTheory.Functor.ext objects (by intros; apply Subsingleton.elim)
  change (FreeGroupoid.map F ⋙ FreeGroupoid.map V) ⋙ FreeGroupoid.map J = FreeGroupoid.map J'
  rw [Functor.assoc,←FreeGroupoid.map_comp,←FreeGroupoid.map_comp,eq]

/-- There is no cut to apply at the initial stage. Changing the
unused mask preserves the whole face order. -/
def initialStageOrderIso (t : Mask X) : Stage Z ∅ t ≃o Stage Z ∅ 0 where
  toFun := uncutCell Z
  invFun x := by
    refine ⟨x.val,?_⟩
    rcases x.val with c|r
    · exact ⟨∅,Finset.empty_subset _,fun h hh => (Finset.notMem_empty h hh).elim⟩
    · trivial
  left_inv x := Subtype.ext (uncut_cell_value Z x)
  right_inv x := by rcases x with ⟨c|r,h⟩ <;> rfl
  map_rel_iff' := by
    intro x y
    change Cell.Face Z (uncutCell Z x).val (uncutCell Z y).val ↔ Cell.Face Z x.val y.val
    rw [uncut_cell_value,uncut_cell_value]

private abbrev common (a : Hyperplane X) := fun x : Stage Z D t => side Z a 0 x ∧ side Z a 1 x

/-- The injectivity obligations for the common edge spaces of
all reachable stages of the filtration. -/
def OverlapFaithful (o : V) : Prop :=
  ∀ (D : Finset (Hyperplane X)) (t : Mask X) (a : Hyperplane X), a ∉ D →
    ∀ (root : FreeGroupoid (Stage Z D t)),
      (AugmentedFoot Z (X := X) (o,0) ⟶ (stageAmbientFunctor Z).obj root) →
        ∀ u : Slice (common (D := D) (t := t) Z a) root,
          Function.Injective ((fromPart (common (D := D) (t := t) Z a)).mapEnd
            (localBase (common (D := D) (t := t) Z a) root u))

theorem ambient_stage_faithful (holds : OverlapFaithful Z o) :
    ∀ (D : Finset (Hyperplane X)) (t : Mask X) (x : FreeGroupoid (Stage Z D t)),
      (AugmentedFoot Z (X := X) (o,0) ⟶ (stageAmbientFunctor Z).obj x) →
        Function.Injective ((stageAmbientFunctor Z).mapEnd x) := by
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro t x _
    let φ := initialStageOrderIso Z t
    let E := ChamberPaths.twoMaps φ.monotone.functor φ.symm.monotone.functor
      (fun x => le_of_eq (φ.symm_apply_apply x)) (fun y => le_of_eq (φ.apply_symm_apply y))
    intro p q same
    exact E.fullyFaithfulFunctor.map_injective same
  | @insert a D fresh ih =>
    intro t
    have adjusted : Function.update t a (t a) = t := by
      funext j
      by_cases eq : j = a
      · subst j
        exact Function.update_self a (t a) t
      · exact Function.update_of_ne eq _ _
    rw [←adjusted]
    intro x route
    let t₀ := Function.update t a (t a)
    let child := childStageFunctor (t := t) Z fresh (t a)
    let parent := stageAmbientFunctor (D := D) (t := t) Z
    have eq : child ⋙ parent = stageAmbientFunctor (D := insert a D) (t := t₀) Z :=
      child_ambient_functor (t := t) Z fresh (t a)
    have reached : AugmentedFoot Z (X := X) (o,0) ⟶ parent.obj (child.obj x) :=
      route ≫ eqToHom (congrArg (fun F => F.obj x) eq.symm)
    have first := child_faithful Z fresh (t a) (child.obj x) (holds D t a fresh (child.obj x) reached) x (𝟙 _)
    have last := ih t (child.obj x) reached
    intro p q same
    have within : (child ⋙ parent).map p = (child ⋙ parent).map q :=
      (congrArg (fun F => F.map p = F.map q) eq).mpr same
    exact first (last within)

end
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage.ambient_stage_faithful
