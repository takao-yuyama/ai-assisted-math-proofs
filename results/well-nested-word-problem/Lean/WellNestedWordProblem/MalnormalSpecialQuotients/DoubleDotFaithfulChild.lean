import WellNestedWordProblem.MalnormalSpecialQuotients.CutSideFaithful
import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotCommonSideFaithful

/-! The two faithful child chambers of a double-dot cut are
precisely the next parity stages. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical CategoryTheory WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover WellNestedWordProblem.MalnormalSpecialQuotients.ChamberGluing
noncomputable section

variable {L V I : Type} {E : L → L → Prop} {X : Local E V} (Z : I → Peripheral X)
variable {D : Finset (Hyperplane X)} {t : Mask X} {a : Hyperplane X}
local instance instDecidableEqHyperplane_wNMSQTDoubleDotFaithfulChild : DecidableEq (Hyperplane X) := Classical.decEq _

theorem allowed_of_child (fresh : a ∉ D) (v : ZMod 2) {c : Cell Z}
    (h : Cell.allowed Z (insert a D) (Function.update t a v) c) : Cell.allowed Z D t c := by
  cases c with
  | inr _ => trivial
  | inl B =>
    obtain ⟨s,sub,fit⟩ := h
    refine ⟨s,sub,?_⟩
    intro j hj
    have different : j ≠ a := fun eq => fresh (eq ▸ hj)
    simpa only [Function.update_of_ne different] using fit j (Finset.mem_insert_of_mem hj)

variable (fresh : a ∉ D)

/-- The side order is the actual next parity stage. -/
def childStageOrderIso (v : ZMod 2) :
    Stage Z (insert a D) (Function.update t a v) ≃o {x : Stage Z D t // side Z a v x} where
  toFun c := ⟨⟨c.val,allowed_of_child Z fresh v c.property⟩,c.property⟩
  invFun c := ⟨c.val.val,c.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

private abbrev common (a : Hyperplane X) := fun x : Stage Z D t => side Z a 0 x ∧ side Z a 1 x

theorem left_stage_faithful
    (root : FreeGroupoid (Stage Z D t))
    (overlap : ∀ u : Slice (common (D := D) (t := t) Z a) root,
      Function.Injective ((fromPart (common (D := D) (t := t) Z a)).mapEnd
        (localBase (common (D := D) (t := t) Z a) root u)))
    (x : FreeGroupoid {x : Stage Z D t // side Z a 0 x})
    (route : root ⟶ (fromPart (side Z a 0)).obj x) :
    Function.Injective ((fromPart (side Z a 0)).mapEnd x) :=
  cut_side_faithful root (side Z a 0) (side Z a 1) overlap
    (fun le h => Cell.ascends Z le h) (fun le h => Cell.ascends Z le h)
    (fun c => Cell.intermediate_union Z a c.val c.property) x route


/-- Reordering the two predicates does not change the based
group map of their common part. -/
theorem swapped_common_faithful (root : FreeGroupoid (Stage Z D t))
    (overlap : ∀ u : Slice (common (D := D) (t := t) Z a) root,
      Function.Injective ((fromPart (common (D := D) (t := t) Z a)).mapEnd
        (localBase (common (D := D) (t := t) Z a) root u)))
    (u : Slice (fun x : Stage Z D t => side Z a 1 x ∧ side Z a 0 x) root) :
    Function.Injective ((fromPart (fun x : Stage Z D t => side Z a 1 x ∧ side Z a 0 x)).mapEnd
      (localBase (fun x : Stage Z D t => side Z a 1 x ∧ side Z a 0 x) root u)) := by
  let A := {x : Stage Z D t // side Z a 1 x ∧ side Z a 0 x}
  let B := {x : Stage Z D t // side Z a 0 x ∧ side Z a 1 x}
  let swap : A ≃o B := {
    toFun c := ⟨c.val,c.property.2,c.property.1⟩
    invFun c := ⟨c.val,c.property.2,c.property.1⟩
    left_inv _ := rfl
    right_inv _ := rfl
    map_rel_iff' := Iff.rfl }
  let E := ChamberPaths.twoMaps swap.monotone.functor swap.symm.monotone.functor
    (fun x => le_of_eq (swap.symm_apply_apply x)) (fun y => le_of_eq (swap.apply_symm_apply y))
  let v : Slice (common (D := D) (t := t) Z a) root := ⟨u.val,u.property.2,u.property.1⟩
  let p := fromPart (fun x : Stage Z D t => side Z a 1 x ∧ side Z a 0 x)
  let q := fromPart (common (D := D) (t := t) Z a)
  have maps : E.functor ⋙ q = p := by
    change FreeGroupoid.map swap.monotone.functor ⋙
      FreeGroupoid.map (show Monotone (Subtype.val : B → Stage Z D t) from fun _ _ h => h).functor =
      FreeGroupoid.map (show Monotone (Subtype.val : A → Stage Z D t) from fun _ _ h => h).functor
    rw [←FreeGroupoid.map_comp]
    rfl
  intro g h same
  apply E.fullyFaithfulFunctor.map_injective
  have inj := overlap v
  apply inj
  change (E.functor ⋙ q).map g = (E.functor ⋙ q).map h
  exact (congrArg (fun F : FreeGroupoid A ⥤ FreeGroupoid (Stage Z D t) => F.map g = F.map h) maps).mpr same

theorem right_stage_faithful
    (root : FreeGroupoid (Stage Z D t))
    (overlap : ∀ u : Slice (common (D := D) (t := t) Z a) root,
      Function.Injective ((fromPart (common (D := D) (t := t) Z a)).mapEnd
        (localBase (common (D := D) (t := t) Z a) root u)))
    (x : FreeGroupoid {x : Stage Z D t // side Z a 1 x})
    (route : root ⟶ (fromPart (side Z a 1)).obj x) :
    Function.Injective ((fromPart (side Z a 1)).mapEnd x) :=
  cut_side_faithful root (side Z a 1) (side Z a 0) (swapped_common_faithful Z root overlap)
    (fun le h => Cell.ascends Z le h) (fun le h => Cell.ascends Z le h)
    (fun c => (Cell.intermediate_union Z a c.val c.property).symm) x route

theorem child_faithful (v : ZMod 2)
    (root : FreeGroupoid (Stage Z D t))
    (overlap : ∀ u : Slice (common (D := D) (t := t) Z a) root,
      Function.Injective ((fromPart (common (D := D) (t := t) Z a)).mapEnd
        (localBase (common (D := D) (t := t) Z a) root u)))
    (x : FreeGroupoid (Stage Z (insert a D) (Function.update t a v)))
    (route : root ⟶ (FreeGroupoid.map (childStageOrderIso Z fresh v).monotone.functor ⋙
      fromPart (side Z a v)).obj x) :
    Function.Injective ((FreeGroupoid.map (childStageOrderIso Z fresh v).monotone.functor ⋙
      fromPart (side Z a v)).mapEnd x) := by
  let φ := childStageOrderIso (t := t) Z fresh v
  let E := ChamberPaths.twoMaps φ.monotone.functor φ.symm.monotone.functor
    (fun x => le_of_eq (φ.symm_apply_apply x)) (fun y => le_of_eq (φ.apply_symm_apply y))
  have faith (w : FreeGroupoid {x : Stage Z D t // side Z a v x})
      (arr : root ⟶ (fromPart (side Z a v)).obj w) :
      Function.Injective ((fromPart (side Z a v)).mapEnd w) := by
    rcases Cell.two v with rfl|rfl
    · exact left_stage_faithful Z root overlap w arr
    · exact right_stage_faithful Z root overlap w arr
  intro p q same
  apply E.fullyFaithfulFunctor.map_injective
  exact faith (E.functor.obj x) route same

end
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage.child_faithful
