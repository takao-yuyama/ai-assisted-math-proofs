import WNBranchSemantics
import WNPlanePumpShape

/-! Pumping contexts retain the ordered sequence of slots and a genuine
exterior branch for every enclosing branch. These witnesses are needed
when changing both the red and the blue derivation independently. -/
namespace WellNestedWordProblem.OrderedBranch.Pumping
open WellNestedMCFG WNPlane.Contexts
variable {T N:Type} {Γ:Grammar T N}

structure Witness (Γ:Grammar T N) (a b:N) extends Ctx Γ a b where
  order : indices terms=List.range (Γ.arity a)
  follow : ∀O,Branch Γ b O → ∃Q,Branch Γ a Q ∧ ∀r:Tuple T,r.length=Γ.arity a →
    render Q r=render O (plug terms r)

private theorem slots_order (d:ℕ) : indices (slots (T:=T) d)=List.range d := by
  unfold indices slots
  induction List.range d with
  | nil => rfl
  | cons i xs ih => exact congrArg (i::·) ih

def identity (Γ:Grammar T N) (a:N) : Witness Γ a a where
  toCtx := WNPlane.Contexts.identity Γ a
  order := slots_order _
  follow O B := ⟨O,B,fun _ len => (congrArg (render O) (slots_act _ _ _ len)).symm⟩

def join {a b c:N} (O:Witness Γ b c) (I:Witness Γ a b) : Witness Γ a c where
  toCtx := WNPlane.Contexts.compose O.toCtx I.toCtx
  order := (compose_order O.terms I.terms (by rw [I.length,O.order])).trans I.order
  follow P br := by
    obtain ⟨Q,bQ,actQ⟩ := O.follow P br
    obtain ⟨S,bS,actS⟩ := I.follow Q bQ
    refine ⟨S,bS,fun r hr => ?_⟩
    rw [actS r hr,actQ _ (by simpa [plug,mapWords] using I.length),compose_act]

private theorem index_weight (v:ℕ→ℕ) (t:Tuple (T⊕ℕ)) :
    size (vweight v) t=MCFG.value v (indices t) := by
  unfold size indices
  induction t.flatten with
  | nil => rfl
  | cons s l ih => cases s with
    | inl t => exact (Nat.zero_add _).trans ih
    | inr j => exact congrArg (v j+·) ih

def frame (wn:Γ.WellNested) (p:Rule T N) (hp:p∈Γ.rules) (args:List (Tuple T))
    (rel:List.Forall₂ Γ.Derives p.body args) (i:Fin p.body.length) : Witness Γ p.body[i] p.head where
  terms := layer p i.val args
  length := by simpa [layer,mapWords] using (Γ.valid p hp).1
  conserved v := (index_weight v _).trans (congrArg (MCFG.value v) (layer_order wn p hp i.val i.isLt args))
  generate r dr := by
    rw [layer_plug p i.val args (by simpa only [←rel.length_eq] using i.isLt)]
    exact .step p hp _ (replace_arg rel i.val i.isLt r dr)
  order := layer_order wn p hp i.val i.isLt args
  follow P br := ⟨WellNestedWordProblem.OrderedBranch.compose P (layer p i.val args),.step br hp i.val i.isLt args rel,
    fun r _ => render_compose P _ r⟩

def Below (Γ:Grammar T N) (s t:State T N) := Γ.Derives s.1 s.2 ∧
  ∃F:Witness Γ s.1 t.1,plug F.terms s.2=t.2

theorem Below.refl {s:State T N} (d:Γ.Derives s.1 s.2) : Below Γ s s :=
  ⟨d,identity Γ s.1,slots_act _ _ _ d.arity⟩
theorem Below.trans {s t u:State T N} (a:Below Γ s t) (b:Below Γ t u) : Below Γ s u := by
  obtain ⟨ds,I,ei⟩ := a
  obtain ⟨_,O,eo⟩ := b
  exact ⟨ds,join O I,by change plug (WNPlane.Contexts.compose O.toCtx I.toCtx).terms _=_; rw [compose_act,ei,eo]⟩
theorem Below.mono {s t:State T N} (a:Below Γ s t) (m:T→ℕ) : size m s.2≤size m t.2 := by
  obtain ⟨ds,F,e⟩ := a
  exact WNPlane.Contexts.Below.mono (G:=Γ) (a:=s) (b:=t) ⟨ds,F.toCtx,e⟩ m

#print axioms frame
#print axioms Below.trans
end WellNestedWordProblem.OrderedBranch.Pumping
