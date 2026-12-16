import WNPlaneContexts

/-! Large terminal weight forces a long chain of one-hole contexts on
which the weight increases strictly. Equal-weight unary steps may have
arbitrary depth. -/
namespace WNPlane.Contexts
open WellNestedMCFG
variable {T N : Type}

abbrev State (T N : Type) := N × Tuple T

def Below (G : Grammar T N) (a b : State T N) : Prop :=
  G.Derives a.1 a.2 ∧ ∃ F : Ctx G a.1 b.1, plug F.terms a.2=b.2

theorem Below.refl {G : Grammar T N} {s : State T N} (d : G.Derives s.1 s.2) : Below G s s :=
  ⟨d,identity G s.1,slots_act _ _ _ d.arity⟩

theorem Below.trans {G : Grammar T N} {a b c : State T N} (h : Below G a b) (k : Below G b c) :
    Below G a c := by
  obtain ⟨da,F,hF⟩ := h
  obtain ⟨_,O,hO⟩ := k
  exact ⟨da,compose O F,by rw [compose_act,hF,hO]⟩

theorem Below.mono {G : Grammar T N} {a b : State T N} (h : Below G a b) (m : T→ℕ) :
    size m a.2 ≤ size m b.2 := by
  obtain ⟨d,F,eq⟩ := h
  rw [←eq,plug_size F m _ d.arity]
  omega

def Chain (G : Grammar T N) (m : T→ℕ) (s : State T N) (t : ℕ) : Prop :=
  ∃ xs : List (State T N), xs.length=t ∧ (∀u∈xs,Below G u s) ∧
    xs.Pairwise (fun u v => Below G v u ∧ size m v.2 < size m u.2)

private theorem chain_lift {G : Grammar T N} {m : T→ℕ} {s u : State T N} {t : ℕ}
    (h : Chain G m u t) (sub : Below G u s) : Chain G m s t := by
  obtain ⟨l,le,hs,hp⟩ := h
  exact ⟨l,le,fun x hx => (hs x hx).trans sub,hp⟩

private theorem chain_extend {G : Grammar T N} {m : T→ℕ} {s u : State T N} {t : ℕ}
    (h : Chain G m u t) (sub : Below G u s) (lt : size m u.2 < size m s.2)
    (d : G.Derives s.1 s.2) : Chain G m s (t+1) := by
  obtain ⟨l,le,hs,hp⟩ := h
  have hx (x) (i : x∈l) := (hs x i).trans sub
  exact ⟨s::l,by simp [le],fun x i => (List.mem_cons.mp i).elim
    (fun e => by subst x; exact Below.refl d) (hx x),List.pairwise_cons.mpr
    ⟨fun x i => ⟨hx x i,lt_of_le_of_lt ((hs x i).mono m) lt⟩,hp⟩⟩

private theorem heavy_child {G : Grammar T N} {Q : N→Tuple T→Prop}
    {ns : List N} {as_ : List (Tuple T)}
    (h : List.Forall₂ (fun n xs => G.Derives n xs ∧ Q n xs) ns as_)
    (m : T→ℕ) (z : ℕ) (large : ns.length*z < WellNestedWordProblem.MCFG.value m as_.flatten.flatten) :
    ∃ ls a rs l ws r, ns=ls++a::rs ∧ as_=l++ws::r ∧ List.Forall₂ G.Derives ls l ∧
      List.Forall₂ G.Derives rs r ∧ G.Derives a ws ∧ Q a ws ∧ z<size m ws := by
  induction h with
  | nil => simp at large
  | @cons n x ns xs hn hr ih =>
    by_cases hx : z<size m x
    · exact ⟨[],n,ns,[],x,xs,rfl,rfl,.nil,hr.imp (fun _ _ v => v.1),hn.1,hn.2,hx⟩
    · have lo : ns.length*z < WellNestedWordProblem.MCFG.value m xs.flatten.flatten := by
        simp only [List.length_cons,Nat.add_mul,Nat.one_mul,List.flatten_cons,List.flatten_append,WellNestedWordProblem.MCFG.value_append] at large
        unfold size at hx
        omega
      obtain ⟨l,a,r,as₁,w,as₂,e,b,h₁,h₂,da,qa,hv⟩ := ih lo
      exact ⟨n::l,a,r,x::as₁,w,as₂,congrArg (List.cons n) e,congrArg (List.cons x) b,.cons hn.1 h₁,h₂,da,qa,hv⟩

theorem large_chain (G : Grammar T N) (wn : G.WellNested) (m : T→ℕ)
    (K : ℕ) (pos : 0<K) (cap : ∀p∈G.rules, WellNestedWordProblem.MCFG.value m (terminals p.terms)+p.body.length ≤ K)
    {a ws} (d : G.Derives a ws) (t : ℕ) (large : K^t < size m ws) :
    Chain G m (a,ws) t := by
  let Q (a : N) (ws : Tuple T) := ∀t, K^t<size m ws → Chain G m (a,ws) t
  suffices h : Q a ws from h t large
  refine Grammar.Derives.rec (motive_1 := fun a ws _ => Q a ws)
    (motive_2 := fun ns args _ => List.Forall₂ (fun n xs => G.Derives n xs ∧ Q n xs) ns args) ?_ .nil ?_ d
  · intro p hp args ha ih t lar
    cases t with
    | zero => exact ⟨[],rfl,by simp,by simp⟩
    | succ t =>
      let s : State T N := (p.head,evalTerms args p.terms)
      have ds := Grammar.Derives.step p hp args ha
      have en := WellNestedWordProblem.MCFG.terminal_contribution_formula m G.arity p args (wn p hp).1 (ha.imp fun _ _ h => h.arity)
      have lk := cap p hp
      have one : 1 ≤ K^t := Nat.one_le_pow t K pos
      have mult := Nat.mul_le_mul_right (K^t) lk
      have lit := Nat.mul_le_mul_left (WellNestedWordProblem.MCFG.value m (terminals p.terms)) one
      have hc : p.body.length*K^t < WellNestedWordProblem.MCFG.value m args.flatten.flatten := by
        simp only [Nat.add_mul] at mult
        simp only [Nat.mul_one] at lit
        change K^(t+1) < WellNestedWordProblem.MCFG.value m (evalTerms args p.terms).flatten at lar
        rw [en,pow_succ'] at lar
        omega
      obtain ⟨ls,b,rs,l,x,r,ep,ea,hl,hr,db,qb,big⟩ := heavy_child ih m _ hc
      let u : State T N := (b,x)
      have sub : Below G u s := ⟨db,frame wn p hp ls rs b ep l r hl hr,
        (frame_action p l r _ x db.arity).trans (congrArg (fun y => evalTerms y p.terms) ea.symm)⟩
      by_cases lt : size m u.2 < size m s.2
      · exact chain_extend (qb t big) sub lt ds
      · have eq := Nat.le_antisymm (sub.mono m) (Nat.le_of_not_lt lt)
        exact chain_lift (qb (t+1) (by change K^(t+1) < size m u.2; rw [eq]; exact lar)) sub
  · intro a b l r d _ h hr
    exact .cons ⟨d,h⟩ hr

end WNPlane.Contexts
