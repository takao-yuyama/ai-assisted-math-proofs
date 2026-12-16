import WNOrderedPumpContext

namespace WellNestedWordProblem.OrderedBranch.Pumping
open WellNestedMCFG
open WNPlane.Contexts (State size plug)
variable {T N:Type} {Γ:Grammar T N}

def Chain (Γ:Grammar T N) (m:T→ℕ) (s:State T N) (t:ℕ) : Prop :=
  ∃l:List (State T N),l.length=t ∧ (∀u∈l,Below Γ u s) ∧
    l.Pairwise (fun u v => Below Γ v u ∧ size m v.2<size m u.2)

private theorem liftChain {m:T→ℕ} {s u:State T N} {t:ℕ} (chain:Chain Γ m u t)
    (sub:Below Γ u s) : Chain Γ m s t := by
  obtain ⟨l,len,all,pairs⟩ := chain
  exact ⟨l,len,fun x hx => (all x hx).trans sub,pairs⟩

private theorem consChain {m:T→ℕ} {s u:State T N} {t:ℕ} (ds:Γ.Derives s.1 s.2)
    (chain:Chain Γ m u t) (sub:Below Γ u s) (lt:size m u.2<size m s.2) : Chain Γ m s (t+1) := by
  obtain ⟨l,len,all,pairs⟩ := chain
  refine ⟨s::l,by simp [len],?_,List.pairwise_cons.mpr ⟨?_,pairs⟩⟩
  · intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact Below.refl ds
    · exact (all x hx).trans sub
  · intro x hx
    exact ⟨(all x hx).trans sub,lt_of_le_of_lt ((all x hx).mono m) lt⟩

private theorem large_slot (m:T→ℕ) (args:List (Tuple T)) (B:ℕ)
    (heavy:args.length*B<MCFG.value m args.flatten.flatten) :
    ∃i:Fin args.length,B<size m args[i] := by
  by_contra! short
  have bound (l:List (Tuple T)) (all:∀x∈l,size m x≤B) :
      MCFG.value m l.flatten.flatten≤l.length*B := by
    induction l with
    | nil => simp
    | cons x xs ih =>
      rw [List.flatten_cons,List.flatten_append,MCFG.value_append,List.length_cons,Nat.succ_mul]
      exact (Nat.add_le_add (all x (by simp)) (ih (fun u hu => all u (by simp [hu])))).trans_eq (Nat.add_comm ..)
  apply (Nat.not_lt_of_ge (bound args ?_)) heavy
  intro x hx
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hx
  exact short ⟨i,hi⟩

theorem large_chain (wn:Γ.WellNested) (m:T→ℕ) (K:ℕ) (pos:0<K)
    (cap:∀p∈Γ.rules,MCFG.value m (terminals p.terms)+p.body.length≤K)
    {a:N} {xs:Tuple T} (d:Γ.Derives a xs) (t:ℕ) (large:K^t<size m xs) : Chain Γ m (a,xs) t := by
  let Q (a:N) (xs:Tuple T) := ∀t,K^t<size m xs → Chain Γ m (a,xs) t
  suffices good:Q a xs from good t large
  refine Grammar.Derives.rec (motive_1:=fun a xs _ => Q a xs)
    (motive_2:=fun ns args _ => List.Forall₂ Q ns args) ?_ .nil (fun _ _ ia ias => .cons ia ias) d
  intro p hp args rel ih count lar
  cases count with
  | zero => exact ⟨[],rfl,by simp,by simp⟩
  | succ count =>
    let s:State T N := (p.head,evalTerms args p.terms)
    have root : Γ.Derives s.1 s.2 := .step p hp args rel
    let L := MCFG.value m (terminals p.terms)
    have one : 1≤K^count := Nat.one_le_pow _ _ pos
    have scale := Nat.mul_le_mul_right (K^count) (cap p hp)
    have lit : L≤L*K^count := by simpa using Nat.mul_le_mul_left L one
    change K^(count+1)<MCFG.value m (evalTerms args p.terms).flatten at lar
    rw [MCFG.terminal_contribution_formula m Γ.arity p args (wn p hp).1 (rel.imp fun _ _ w => w.arity),pow_succ'] at lar
    rw [Nat.add_mul] at scale
    have heavy : args.length*K^count<MCFG.value m args.flatten.flatten := by
      rw [←rel.length_eq]; dsimp [L] at lit; omega
    obtain ⟨i,big⟩ := large_slot m args _ heavy
    let j:Fin p.body.length := ⟨i.val,by rw [rel.length_eq]; exact i.isLt⟩
    let u:State T N := (p.body[j],args[i])
    have dj := rel.get j.isLt i.isLt
    have sub : Below Γ u s := by
      refine ⟨dj,frame wn p hp args rel j,?_⟩
      change plug (layer p i.val args) args[i]=evalTerms args p.terms
      rw [layer_plug _ _ _ i.isLt]
      change evalTerms (args.set i.val (args[i.val]'i.isLt)) p.terms=evalTerms args p.terms
      rw [List.set_getElem_self]
    have inductionHyp := ih.get j.isLt i.isLt
    by_cases lt : size m u.2<size m s.2
    · exact consChain root (inductionHyp count big) sub lt
    · apply liftChain (u:=u) _ sub
      apply inductionHyp
      have eq := (sub.mono m).antisymm (Nat.le_of_not_lt lt)
      change K^(count+1)<size m u.2
      rw [eq]
      change K^(count+1)<MCFG.value m (evalTerms args p.terms).flatten
      rwa [MCFG.terminal_contribution_formula m Γ.arity p args (wn p hp).1 (rel.imp fun _ _ w => w.arity),pow_succ']

#print axioms large_chain
end WellNestedWordProblem.OrderedBranch.Pumping
