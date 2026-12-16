import WNOrderedPumpRepetition

/-! Two fixed iterates of an ordered pumping context have the same
distribution of visible input slots, even on arbitrary new red tuples.
Their terminal increments differ by a fixed positive multiplier. -/
namespace WNPlane.MarkedRepetition
open WellNestedMCFG Contexts
open WellNestedWordProblem.OrderedBranch.Pumping (Witness)
variable {T B N:Type} {Γ:Grammar T N} {a:N}

def iter (I:Witness Γ a a) : ℕ→Witness Γ a a
  | 0 => WellNestedWordProblem.OrderedBranch.Pumping.identity Γ a
  | k+1 => WellNestedWordProblem.OrderedBranch.Pumping.join I (iter I k)

theorem charge (I:Witness Γ a a) (m:T→ℕ) (k:ℕ) :
    size (tweight m) (iter I k).terms = k*size (tweight m) I.terms := by
  induction k with
  | zero =>
    change size _ (slots _)=_
    simp [slots,size,tweight,Function.comp_def,WellNestedWordProblem.MCFG.value]
  | succ k ih =>
    change size _ (mapWords (block (fun t => [Sum.inl t]) (iter I k).terms) I.terms)=_
    rw [act_size I.toCtx _ _ _ (iter I k).length]
    simp only [WellNestedWordProblem.MCFG.value_cons,WellNestedWordProblem.MCFG.value_nil,Nat.add_zero,tweight,Sum.elim_inl] at *
    rw [ih,Nat.succ_mul,Nat.add_comm]

theorem plug_iter (I:Witness Γ a a) (k:ℕ) (r:Tuple T) (len:r.length=Γ.arity a) :
    plug (iter I k).terms r = (plug I.terms)^[k] r := by
  induction k with
  | zero => exact slots_act _ _ _ len
  | succ k ih =>
    change plug (Contexts.compose I.toCtx (iter I k).toCtx).terms _=_
    rw [compose_act,ih,Function.iterate_succ_apply']

theorem original_visible (I:Witness Γ a a) (f:T→List B) (r:Tuple T) (len:r.length=Γ.arity a)
    (same:mapWords f (plug I.terms r)=mapWords f r) (k:ℕ) :
    mapWords f (plug (iter I k).terms r)=mapWords f r := by
  induction k with
  | zero => rw [plug_iter _ _ _ len]; exact rfl
  | succ k ih =>
    change mapWords f (plug (Contexts.compose I.toCtx (iter I k).toCtx).terms r)=_
    rw [compose_act,visible_action,ih,←visible_action,same]

theorem stable (I:Witness Γ a a) (f:T→List B) (quiet:Quiet f I.terms) :
    ∃j k:ℕ,j<k ∧ ∀r:Tuple T,
      mapWords f (plug (iter I j).terms r)=mapWords f (plug (iter I k).terms r) := by
  classical
  let P := (patterns (Γ.arity a)).toFinset
  let c (i:Fin (P.card+1)) : P := ⟨shape (iter I i.val).terms,List.mem_toFinset.mpr (shape_mem (iter I i.val).toCtx)⟩
  obtain ⟨i,j,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt c (by simp)
  have compare (x y:Fin (P.card+1)) (e:c x=c y) (r:Tuple T) :
      mapWords f (plug (iter I x.val).terms r)=mapWords f (plug (iter I y.val).terms r) := by
    have q (k:ℕ) : Quiet f (iter I k).terms := by
      unfold Quiet; rw [charge,quiet,Nat.mul_zero]
    rw [visible_action,visible_action,quiet_action (q x.val),quiet_action (q y.val)]
    exact congrArg _ (congrArg Subtype.val e)
  rcases lt_or_gt_of_ne ne with lt|gt
  · exact ⟨i.val,j.val,lt,compare i j eq⟩
  · exact ⟨j.val,i.val,gt,compare j i eq.symm⟩

#print axioms stable
end WNPlane.MarkedRepetition
