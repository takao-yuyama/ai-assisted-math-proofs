import WNPlanePumpShape
import WNGroupExponents
import WNPlaneCyclic

/-! Four ordered blocks record two powers and two ambient group spellings.
The visible projection retains both ambient words, in their original order. -/
namespace WNPlane.PowerCoding
open WellNestedMCFG WNPlane.Contexts
open MullerSchupp.GrammarDifferences (read)
open TreeAdjoiningLanguages.MonoidWordMarking (Marking)
variable {T G : Type}

abbrev Token (T : Type) := Option T ⊕ Option T

def encode (p : ℕ) (u : List T) (q : ℕ) (v : List T) : List (Token T) :=
  List.replicate p (.inl none) ++ u.map (fun t => .inl (some t)) ++
    List.replicate q (.inr none) ++ v.map (fun t => .inr (some t))

def tag : Token T → Fin 4
  | .inl none => 0
  | .inl (some _) => 1
  | .inr none => 2
  | .inr (some _) => 3

def visible : Token T → List (T⊕T)
  | .inl none | .inr none => []
  | .inl (some t) => [.inl t]
  | .inr (some t) => [.inr t]

def weight : Token T → ℕ
  | .inl none => 1
  | _ => 0

theorem tags (p : ℕ) (u : List T) (q : ℕ) (v : List T) :
    (encode p u q v).map tag =
      List.replicate p 0 ++ List.replicate u.length 1 ++ List.replicate q 2 ++ List.replicate v.length 3 := by
  simp [encode,tag,List.map_map,Function.comp_def,List.map_const']

theorem visible_encode (p : ℕ) (u : List T) (q : ℕ) (v : List T) :
    (encode p u q v).flatMap visible = u.map Sum.inl ++ v.map Sum.inr := by
  simp [encode,visible,List.flatMap_map,List.flatMap_replicate,←List.map_eq_flatMap]

theorem weight_encode (p : ℕ) (u : List T) (q : ℕ) (v : List T) :
    WellNestedWordProblem.MCFG.value weight (encode p u q v)=p := by
  have num {X} (f : X→Token T) (k : ℕ) (h : ∀x, weight (f x)=k) (w : List X) :
      WellNestedWordProblem.MCFG.value weight (w.map f)=k*w.length := by
    induction w with | nil => simp | cons x w ih => simp [ih,h,Nat.mul_succ,Nat.add_comm]
  have rep (t : Token T) (k : ℕ) : WellNestedWordProblem.MCFG.value weight (List.replicate k t)=weight t*k := by
    induction k with | zero => simp | succ k ih => simp [List.replicate_succ,ih,Nat.mul_succ,Nat.add_comm]
  simp [encode,rep,weight]
  constructor
  · exact (num (fun t => Sum.inl (some t)) 0 (fun _ => rfl) u).trans (Nat.zero_mul _)
  · exact (num (fun t => Sum.inr (some t)) 0 (fun _ => rfl) v).trans (Nat.zero_mul _)

theorem sorted (p : ℕ) (u : List T) (q : ℕ) (v : List T) :
    ((encode p u q v).map tag).Pairwise (· ≤ ·) := by
  rw [tags]
  simp [List.pairwise_append,List.mem_append,List.mem_replicate]
  grind

theorem decode {w : List (Token T)} (h : (w.map tag).Pairwise (· ≤ ·)) :
    ∃p u q v,w=encode p u q v := by
  induction w with
  | nil => exact ⟨0,[],0,[],rfl⟩
  | cons a w ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp h
    obtain ⟨p,u,q,v,rfl⟩ := ih tail
    rw [tags] at head
    have zeros (t : Fin 4) (i : t<tag a) : t ∉
        (List.replicate p 0 ++ List.replicate u.length 1 ++ List.replicate q 2 ++ List.replicate v.length 3) :=
      fun mem => (not_le.mpr i) (head _ mem)
    have np (h₀ : 0<tag a) : p=0 := by
      by_contra ne
      exact zeros 0 h₀ (by simp [List.mem_replicate,ne])
    have nu (h₁ : 1<tag a) : u=[] := by
      by_contra ne
      exact zeros 1 h₁ (by simp [List.mem_replicate,ne])
    have nq (h₂ : 2<tag a) : q=0 := by
      by_contra ne
      exact zeros 2 h₂ (by simp [List.mem_replicate,ne])
    cases a with
    | inl a =>
      cases a with
      | none => exact ⟨p+1,u,q,v,by simp [encode,List.replicate_succ]⟩
      | some t =>
        have := np (by simp only [tag]; decide)
        subst p
        exact ⟨0,t::u,q,v,by simp [encode]⟩
    | inr a =>
      cases a with
      | none =>
        have := np (by simp only [tag]; decide); have := nu (by simp only [tag]; decide)
        subst p; subst u
        exact ⟨0,[],q+1,v,by simp [encode,List.replicate_succ]⟩
      | some t =>
        have := np (by simp only [tag]; decide); have := nu (by simp only [tag]; decide); have := nq (by simp only [tag]; decide)
        subst p; subst u; subst q
        exact ⟨0,[],0,t::v,by simp [encode]⟩

attribute [local instance] WNPlane.projectInstance

def evalTok [Group G] (ev : T→G) (a b : G) : Token T → G
  | .inl none => a⁻¹
  | .inr none => b
  | .inl (some t) | .inr (some t) => ev t

theorem eval_encode [Group G] (ev : T→G) (a b : G) (p : ℕ) (u : List T) (q : ℕ) (v : List T) :
    read (evalTok ev a b) (encode p u q v)=(a^p)⁻¹*read ev u*b^q*read ev v := by
  have side (f : T→Token T) (same : ∀t,evalTok ev a b (f t)=ev t) (w : List T) :
      read (evalTok ev a b) (w.map f)=read ev w := by
    induction w with | nil => rfl | cons t w ih => change _ * _ = _ * _; rw [same,ih]
  have rep (t : Token T) (n : ℕ) : read (evalTok ev a b) (List.replicate n t)=(evalTok ev a b t)^n := by
    induction n with | zero => exact (pow_zero _).symm | succ n ih => rw [List.replicate_succ,pow_succ']; exact congrArg (_ * ·) ih
  simp only [encode,MullerSchupp.GrammarDifferences.read_append,rep,side (fun t => Sum.inl (some t)) (fun _ => rfl),
    side (fun t => Sum.inr (some t)) (fun _ => rfl)]
  change (a⁻¹)^p * _ * _ * _=_
  rw [inv_pow]; rfl

def LanguageOf [Group G] (ev : T→G) (a b : G) : Language (Token T) :=
  {w | read (evalTok ev a b) w=1 ∧ (w.map tag).Pairwise (· ≤ ·)}

theorem language_wn [Group G] {ev : T→G} (m : Marking ev) (orig : IsWellNestedMCFL {w | read ev w=1}) (a b : G) :
    IsWellNestedMCFL (LanguageOf ev a b) := by
  classical
  let _ := finite_of_list m.letters m.all
  let _ := Fintype.ofFinite T
  let alph : List (Token T) := Finset.univ.toList
  have ambient := word_problem_pull m alph (fun t => by simp [alph]) (evalTok ev a b) orig
  have ambient' : IsWellNestedMCFL {w | read (evalTok ev a b) w=1} := ambient
  let sig (w : List (Token T)) := WellNestedWordProblem.BoundedSlices.summary (w.map tag)
  have cat (u u' v v' : List (Token T)) (e : sig u=sig u') (e' : sig v=sig v') :
      sig (u++v)=sig (u'++v') := by
    simpa [sig,List.map_append] using WellNestedWordProblem.BoundedSlices.summary_append _ _ _ _ e e'
  simpa [LanguageOf,sig,WellNestedWordProblem.BoundedSlices.summary] using regular_closed ambient' sig cat (fun s => s.2=true)

theorem vis_inj {u v u' v' : List T}
    (eq : u.map Sum.inl ++ v.map Sum.inr = (u'.map Sum.inl ++ v'.map Sum.inr : List (T⊕T))) :
    u=u' ∧ v=v' := by
  constructor
  · simpa [List.filterMap_map,Function.comp_def,Sum.getLeft?,Sum.getRight?,List.filterMap_none] using congrArg (List.filterMap Sum.getLeft?) eq
  · simpa [List.filterMap_map,Function.comp_def,Sum.getLeft?,Sum.getRight?,List.filterMap_none] using congrArg (List.filterMap Sum.getRight?) eq

/-- One positive exponent suffices simultaneously for all conjugators of
nonzero, equal positive powers of two fixed elements. -/
theorem uniform_conjugate_power [Group G] {ev : T→G} (m : Marking ev)
    (wn : IsWellNestedMCFL {w | read ev w=1}) (a b : G) (order : ¬IsOfFinOrder a) :
    ∃ M : ℕ, 0<M ∧ ∀g:G, (∃p:ℕ,0<p ∧ a^p=MulAut.conj g (b^p)) →
      a^M=MulAut.conj g (b^M) := by
  classical
  let _ := finite_of_list m.letters m.all
  let _ := Fintype.ofFinite T
  obtain ⟨k,P,hP,hl⟩ := language_wn m wn a b
  let steps_ := steps P visible weight
  let cap := steps_.sum
  refine ⟨Nat.factorial cap,Nat.factorial_pos _,?_⟩
  intro g h
  obtain ⟨p,hp,ep⟩ := h
  let c := MulAut.conj g b
  have e : a^p=c^p := ep.trans (map_pow _ _ _)
  have cp (j : ℕ) : a^(p*j)=c^(p*j) := by rw [pow_mul,e,pow_mul]
  have exactExp {i j : ℕ} (ex : a^i=c^j) : i=j := by
    apply Nat.eq_of_mul_eq_mul_left hp
    apply injective_pow_iff_not_isOfFinOrder.mpr order
    calc a^(p*i) = (a^i)^p := by rw [←pow_mul,Nat.mul_comm]
         _ = (c^j)^p := congrArg (·^p) ex
         _ = c^(p*j) := by rw [←pow_mul,Nat.mul_comm]
         _ = a^(p*j) := (cp _).symm
  obtain ⟨u,hu⟩ := m.generates g
  obtain ⟨v,hv⟩ := m.generates g⁻¹
  have agree (i j : ℕ) : encode i u j v∈P.language ↔ a^i=c^j := by
    rw [hl]
    change (read (evalTok ev a b) (encode i u j v)=1 ∧ _) ↔ _
    rw [eval_encode,hu,hv,show c^j=g*b^j*g⁻¹ from (map_pow (MulAut.conj g) b j).symm]
    have hi := sorted i u j v
    simpa [mul_assoc,hi] using (show ((a^i)⁻¹*(g*b^j*g⁻¹)=1) ↔ a^i=g*b^j*g⁻¹ from inv_mul_eq_one)
  let L := u.length+v.length
  let Bnd := (base P weight)^((colors (B:=T⊕T) P L).length+1)
  let n := p*(Bnd+1)
  let w := encode n u n v
  have d := (agree n n).mpr (cp (Bnd+1))
  have heavy : Bnd<n := by
    have mpos := Nat.mul_le_mul_right (Bnd+1) hp
    change Bnd+1≤p*(Bnd+1)
    simpa only [Nat.one_mul] using mpos
  have large : Bnd<size weight [w] := by simpa [size,w,weight_encode] using heavy
  have len : (color visible (P.start,[w])).2.flatten.length≤L := by
    simp [color,mapWords,w,visible_encode,L]
  obtain ⟨h,mem,pos,ys,dy,vis,wt⟩ := uniform_fiber P hP visible weight
    (s:=(P.start,[w])) d L len large
  have hy : ys.length=1 := dy.arity.trans P.start_arity
  obtain ⟨y,rfl⟩ := List.length_eq_one_iff.mp hy
  have gen : y∈LanguageOf ev a b := hl ▸ (show y∈P.language from dy)
  obtain ⟨i,u',j,v',rfl⟩ := decode gen.2
  have vv : u'.map Sum.inl ++ v'.map Sum.inr = (u.map Sum.inl ++ v.map Sum.inr : List (T⊕T)) := by
    simpa [mapWords,w,visible_encode] using vis
  obtain ⟨rfl,rfl⟩ := vis_inj vv
  have ix : i=n+h := by simpa [size,w,weight_encode] using wt
  have ej := (agree i j).mp dy
  have ij := exactExp ej
  subst j; subst i
  have ch : a^h=c^h := by
    rw [pow_add,pow_add,cp (Bnd+1)] at ej
    exact mul_left_cancel ej
  have bd {l : List ℕ} (hm : h∈l) : h≤l.sum := by
    induction l with | nil => simp at hm | cons x xs ih => rcases List.mem_cons.mp hm with rfl|hx <;> simp only [List.sum_cons]; omega; have := ih hx; omega
  obtain ⟨t,ht⟩ := Nat.dvd_factorial pos (bd (l:=steps_) mem)
  change a^(Nat.factorial cap)=_
  rw [map_pow,show Nat.factorial cap=h*t from ht,pow_mul,ch,pow_mul]

#print axioms uniform_conjugate_power

end WNPlane.PowerCoding

