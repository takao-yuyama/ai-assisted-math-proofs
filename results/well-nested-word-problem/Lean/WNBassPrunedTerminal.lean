import WNBassPrunedAction
import WNBassCommensuratingTree
namespace WellNestedWordProblem.BassSerre.Pruning
open MullerSchupp.GroupTree MullerSchupp.GroupTreeSubdivision
attribute [local instance] WNPlane.projectInstance
variable {G V:Type} [Group G] {t:Rooted V} (a:Action G V t)
theorem cancel_act (g:G) (v:V):a.act g⁻¹ (a.act g v)=v:=by rw [←act_mul,inv_mul_cancel]; exact a.unit _
theorem terminal_move (g:G) (v:V):Terminal t (a.act g v) ↔ Terminal t v:=by
  have forward (h:G) (w:V) (ter:Terminal t w):Terminal t (a.act h w):=by
    intro p q hp hq
    have ep:=a.edge h⁻¹ hp
    have eq:=a.edge h⁻¹ hq
    rw [cancel_act] at ep eq
    have e:=congrArg (a.act h) (ter _ _ ep eq)
    simpa only [←act_mul,mul_inv_cancel,show ∀v,a.act 1 v=v from a.unit] using e
  exact ⟨fun ter=>cancel_act a g v ▸ forward g⁻¹ _ ter,forward g v⟩
theorem neighbor (nf:¬∃v,∀g,a.act g v=v) (x:V):∃y,t.Adj x y:=by
  by_cases h:x=t.root
  · subst x; obtain ⟨g,ng⟩:∃g,a.act g t.root≠t.root:=by by_contra! fix; exact nf ⟨t.root,fix⟩
    exact CyclicVertex.root_neighbor _ ng
  · exact ⟨t.parent x,Or.inl ⟨h,rfl⟩⟩

theorem branch (v:V) (h:¬Terminal t v):∃x y,x≠y ∧ t.Adj v x ∧ t.Adj v y:=by
  by_contra! bad
  apply h
  exact fun x y hx hy=>by by_contra ne; exact bad x y ne hx hy

#print axioms terminal_move
end WellNestedWordProblem.BassSerre.Pruning
