import WNOrderedPumpRepetition

/-! Choose finitely many ordered representative insertions before the
visible words or enclosing branches are chosen. The inserted occurrence
retains its actual upper and lower grammar positions. -/
namespace WellNestedWordProblem.OrderedBranch.Pumping
open WellNestedMCFG
open WNPlane.Contexts (Ctx State size plug color colors base shape patterns Quiet tweight mapWords)
variable {T B N:Type} {Γ:Grammar T N}

abbrev Key (Γ:Grammar T N) := (a:N) × Fin (patterns (Γ.arity a)).length

def Good (Γ:Grammar T N) (f:T→List B) (m:T→ℕ) (k:Key Γ) (I:Witness Γ k.1 k.1) : Prop :=
  shape I.terms=(patterns (Γ.arity k.1))[k.2] ∧ Quiet f I.terms ∧ 0<size (tweight m) I.terms

noncomputable def chosen (Γ:Grammar T N) (f:T→List B) (m:T→ℕ) (k:Key Γ) : Option (Witness Γ k.1 k.1) := by
  classical
  exact if h:∃I,Good Γ f m k I then some h.choose else none

theorem chosen_spec (Γ:Grammar T N) (f:T→List B) (m:T→ℕ) (k:Key Γ)
    (h:∃I,Good Γ f m k I) : ∃I,chosen Γ f m k=some I ∧ Good Γ f m k I := by
  classical
  exact ⟨h.choose,by simp [chosen,h],h.choose_spec⟩

theorem uniform [Fintype N] [Fintype B] (Γ:Grammar T N) (wn:Γ.WellNested) (f:T→List B) (m:T→ℕ)
    {s:State T N} (der:Γ.Derives s.1 s.2) (L:ℕ) (len:(color f s).2.flatten.length≤L)
    (large:(base Γ m)^((colors (B:=B) Γ L).length+1)<size m s.2) :
    ∃(k:Key Γ) (r:Tuple T) (O:Witness Γ k.1 s.1) (I:Witness Γ k.1 k.1),
      chosen Γ f m k=some I ∧ Good Γ f m k I ∧ Γ.Derives k.1 r ∧ plug O.terms r=s.2 ∧
        mapWords f (plug I.terms r)=mapWords f r := by
  classical
  obtain ⟨a,r,F,⟨dr,O,outer⟩,fixed,larger⟩ := repetition Γ wn f m der L len large
  have quiet := WNPlane.Contexts.quiet_of_fixed F.toCtx f r dr.arity fixed
  have pos : 0<size (tweight m) F.terms := by
    have w := WNPlane.Contexts.plug_size F.toCtx m r dr.arity
    omega
  obtain ⟨j,hj,key⟩ := List.mem_iff_getElem.mp (WNPlane.Contexts.shape_mem F.toCtx)
  let k:Key Γ := ⟨a,⟨j,hj⟩⟩
  obtain ⟨I,selected,good⟩ := chosen_spec Γ f m k ⟨F,key.symm,quiet,pos⟩
  refine ⟨k,r,O,I,selected,good,dr,outer,?_⟩
  rw [WNPlane.Contexts.visible_action,WNPlane.Contexts.quiet_action good.2.1]
  have same : shape I.terms=shape F.terms := good.1.trans key
  rw [same]
  exact (WNPlane.Contexts.quiet_action quiet _).symm.trans ((WNPlane.Contexts.visible_action f F.terms r).symm.trans fixed)

#print axioms uniform
end WellNestedWordProblem.OrderedBranch.Pumping
