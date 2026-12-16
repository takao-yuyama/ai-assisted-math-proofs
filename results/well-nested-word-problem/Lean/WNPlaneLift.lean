import WNPlaneMap
import Mathlib.Data.List.Sigma

/-! Inverse letter projections. Derivations are lifted by splitting the marked
output at the terminal and child boundaries of the original rule. -/
namespace WNPlane
open WellNestedMCFG

variable {A B N : Type*}

def onSym (f : B → A) : Symbol B → Symbol A := Sum.map f id
def onTerms (f : B → A) (ts : List (Term B)) := ts.map (List.map (onSym f))
def onRule (f : B → A) (p : Rule B N) : Rule A N := ⟨p.head,p.body,onTerms f p.terms⟩

theorem sub_single (f : B → A) (s : Symbol B) : sub (fun b => [f b]) s = [onSym f s] := by
  cases s <;> rfl

theorem onTerms_sub (f : B → A) (ts : List (Term B)) :
    onTerms f ts = subTerms (fun b => [f b]) ts := by
  simp [onTerms,subTerms,funext (sub_single f),List.map_eq_flatMap]

theorem onVars (f : B → A) (ts : List (Term B)) : vars (onTerms f ts) = vars ts :=
  (onTerms_sub f ts) ▸ subVars _ ts

theorem onEval (f : B → A) (args : List (Tuple B)) (ts : List (Term B)) :
    evalTerms (args.map (List.map (List.map f))) (onTerms f ts) = (evalTerms args ts).map (List.map f) := by
  simpa only [onTerms_sub,List.map_eq_flatMap] using evalSub (fun b => [f b]) args ts

theorem onSym_fiber [Finite B] (f : B → A) (s : Symbol A) : {t | onSym f t = s}.Finite := by
  classical
  cases s with
  | inl a =>
    apply (Set.finite_range (Sum.inl (β := Variable) : B → Symbol B)).subset
    rintro (b|v) h
    · exact ⟨b,rfl⟩
    · cases h
  | inr v =>
    apply (Set.finite_singleton (Sum.inr v : Symbol B)).subset
    rintro (b|u) h
    · cases h
    · exact congrArg Sum.inr (Sum.inr.inj h)

theorem onRule_fiber [Finite B] (f : B → A) (p : Rule A N) : {q | onRule f q = p}.Finite := by
  apply ((list_fiber (list_fiber (onSym_fiber f)) p.terms).image (Rule.mk p.head p.body)).subset
  rintro ⟨head,body,terms⟩ h
  obtain ⟨rfl,rfl,ht⟩ := Rule.mk.inj h
  exact ⟨terms,ht,rfl⟩

def liftGrammar [Finite B] (G : Grammar A N) (f : B → A) : Grammar B N where
  arity := G.arity
  arity_pos := G.arity_pos
  start := G.start
  start_arity := G.start_arity
  rules := onRule f ⁻¹' G.rules
  rules_finite := by
    apply (G.rules_finite.biUnion (fun p _ => onRule_fiber f p)).subset
    exact fun q h => Set.mem_iUnion₂.mpr ⟨_,h,rfl⟩
  valid := by
    intro p hp
    have h := G.valid (onRule f p) hp
    exact ⟨by simpa [onRule,onTerms] using h.1,by simpa only [onRule,onVars] using h.2⟩

theorem liftWN [Finite B] (G : Grammar A N) (wn : G.WellNested) (f : B → A) :
    (liftGrammar G f).WellNested := by
  intro p hp
  simpa only [Rule.WellNested,liftGrammar,onRule,onVars] using wn (onRule f p) hp

theorem lift_sound [Finite B] (G : Grammar A N) (f : B → A) {n : N} {ws : Tuple B}
    (h : (liftGrammar G f).Derives n ws) : G.Derives n (ws.map (List.map f)) := by
  refine Grammar.Derives.rec
    (motive_1 := fun n ws _ => G.Derives n (ws.map (List.map f)))
    (motive_2 := fun ns args _ => List.Forall₂ G.Derives ns (args.map (List.map (List.map f))))
    ?_ .nil (fun _ _ a b => .cons a b) h
  intro p hp args _ ih
  rw [←onEval]
  exact Grammar.Derives.step (G := G) (onRule f p) hp _ ih

/-- The words attached to the literal and variable occurrences in one row. -/
abbrev Chunk (A B : Type*) := Symbol A × List B

theorem splitTerm (f : B → A) (args : List (Tuple A)) (t : Term A) (v : Word B)
    (h : v.map f = t.flatMap (evalSymbol args)) :
    ∃ cs : List (Chunk A B), cs.map Prod.fst = t ∧ cs.flatMap Prod.snd = v ∧
      ∀ c ∈ cs, c.2.map f = evalSymbol args c.1 := by
  induction t generalizing v with
  | nil =>
    exact ⟨[],rfl,(List.map_eq_nil_iff.mp h).symm,by simp⟩
  | cons s t ih =>
    obtain ⟨l,r,rfl,hl,hr⟩ := List.map_eq_append_iff.mp h
    obtain ⟨cs,ht,hv,hc⟩ := ih r hr
    exact ⟨(s,l)::cs,by simp [ht],by simp [hv], fun c z => (List.mem_cons.mp z).elim
      (fun e => e ▸ hl) (hc c)⟩

theorem splitRows (f : B → A) (args : List (Tuple A)) (ts : List (Term A)) (vs : Tuple B)
    (h : vs.map (List.map f) = evalTerms args ts) :
    ∃ rows : List (List (Chunk A B)), rows.map (List.map Prod.fst) = ts ∧
      rows.map (List.flatMap Prod.snd) = vs ∧ ∀ c ∈ rows.flatten, c.2.map f = evalSymbol args c.1 := by
  induction ts generalizing vs with
  | nil => exact ⟨[],rfl,(List.map_eq_nil_iff.mp h).symm,by simp⟩
  | cons t ts ih =>
    cases vs with
    | nil => cases h
    | cons v vs =>
      obtain ⟨hv,hvs⟩ := List.cons.inj h
      obtain ⟨cs,ht,he,hc⟩ := splitTerm f args t v hv
      obtain ⟨rows,hrows,hes,hcs⟩ := ih _ hvs
      exact ⟨cs::rows,by simp [ht,hrows],by simp [he,hes], fun c hc' =>
        (List.mem_append.mp hc').elim (hc c) (hcs c)⟩

def refs (cs : List (Chunk A B)) : List (Variable × List B) :=
  cs.filterMap (fun c => match c.1 with | .inl _ => none | .inr v => some (v,c.2))

theorem refsKeys (cs : List (Chunk A B)) : (refs cs).map Prod.fst = vars [cs.map Prod.fst] := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨s,w⟩ := c
    cases s <;> simpa [refs,vars,List.filterMap_cons] using ih

theorem ref_mem (cs : List (Chunk A B)) (v : Variable) (w : List B) :
    (v,w) ∈ refs cs ↔ (.inr v,w) ∈ cs := by
  unfold refs
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨⟨b,u⟩,hu,e⟩
    cases b with
    | inl a => cases e
    | inr z => obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj e); exact hu
  · intro h; exact ⟨(_,w),h,rfl⟩

private theorem bodyNodup (arity : N→ℕ) (ns : List N) : (bodyVariables arity ns).Nodup := by
  apply List.nodup_flatMap.mpr
  constructor
  · intro p hp
    apply List.Nodup.map (fun _ _ h => (Prod.mk.inj h).2) (List.nodup_range)
  · have hd := List.nodup_zipIdx_map_snd ns
    rw [List.Nodup,List.pairwise_map] at hd
    apply hd.imp
    intro p q neq x hx hx'
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨j,_,e⟩ := List.mem_map.mp hx'
    exact neq (Prod.mk.inj e).1.symm

private theorem keys_unique (ls : List (Variable × List B)) (nd : (ls.map Prod.fst).Nodup)
    {v : Variable} {a b : List B} (ha : (v,a) ∈ ls) (hb : (v,b) ∈ ls) : a=b := by
  induction ls with
  | nil => cases ha
  | cons z ls ih =>
    have h := List.nodup_cons.mp nd
    rcases List.mem_cons.mp ha with e|a'
    · rcases List.mem_cons.mp hb with f|b'
      · exact (Prod.mk.inj (e.trans f.symm)).2
      · subst z; exact False.elim (h.1 (List.mem_map_of_mem (f := Prod.fst) b' : v∈_))
    · rcases List.mem_cons.mp hb with e|b'
      · subst z; exact False.elim (h.1 (List.mem_map_of_mem (f := Prod.fst) a' : v∈_))
      · exact ih h.2 a' b'

noncomputable def selectCell (rows : List (List (Chunk A B))) (sec_ : A → B)
    (args : List (Tuple A)) (v : Variable) : List B := open Classical in
  if h : ∃ w, (v,w) ∈ refs rows.flatten then h.choose else (evalSymbol args (.inr v)).map sec_

theorem select_here {rows : List (List (Chunk A B))} (sec_ : A → B) (args : List (Tuple A))
    (nd : ((refs rows.flatten).map Prod.fst).Nodup) {v w} (h : (.inr v,w) ∈ rows.flatten) :
    selectCell rows sec_ args v = w := by
  have hm := (ref_mem _ _ _).mpr h
  have hx : ∃ a, (v,a) ∈ refs rows.flatten := ⟨w,hm⟩
  simp only [selectCell,dite_eq_left hx]
  exact keys_unique _ nd hx.choose_spec hm

theorem select_plain (f : B → A) {rows : List (List (Chunk A B))} (sec_ : A → B)
    (sec_ok : ∀ a, f (sec_ a) = a) (args : List (Tuple A))
    (valid : ∀ c ∈ rows.flatten, c.2.map f = evalSymbol args c.1) (v : Variable) :
    (selectCell rows sec_ args v).map f = evalSymbol args (.inr v) := by
  classical
  unfold selectCell
  split
  next h => exact valid _ ((ref_mem _ _ _).mp h.choose_spec)
  next => simp [List.map_map,Function.comp_def,sec_ok]

def cellArray (args : List (Tuple A)) (cell : Variable → List B) : List (Tuple B) :=
  List.ofFn fun i : Fin args.length => List.ofFn fun j : Fin args[i].length => cell (i.val,j.val)

theorem array_plain (f : B→A) (args : List (Tuple A)) (cell : Variable → List B)
    (hc : ∀ v, (cell v).map f = evalSymbol args (.inr v)) :
    (cellArray args cell).map (List.map (List.map f)) = args := by
  apply List.ext_getElem (by simp [cellArray])
  intro i hi hi'
  simp only [List.getElem_map,List.getElem_ofFn,cellArray]
  apply List.ext_getElem (by simp)
  intro j hj hj'
  simp only [List.getElem_map,List.getElem_ofFn]
  simpa [evalSymbol,List.getD_eq_getElem?_getD,hi',hj'] using hc (i,j)

theorem array_cell (f : B→A) (args : List (Tuple A)) (cell : Variable → List B)
    (hc : ∀ v, (cell v).map f = evalSymbol args (.inr v)) (v : Variable) :
    evalSymbol (cellArray args cell) (.inr v) = cell v := by
  obtain ⟨i,j⟩ := v
  have h := hc (i,j)
  by_cases hi : i < args.length
  · by_cases hj : j < args[i].length
    · simp [evalSymbol,cellArray,List.getD_eq_getElem?_getD,hi,hj]
    · have e : cell (i,j)=[] := by simpa [evalSymbol,List.getD_eq_getElem?_getD,hi,hj] using h
      simp [evalSymbol,cellArray,List.getD_eq_getElem?_getD,hi,hj,e]
  · have e : cell (i,j)=[] := by simpa [evalSymbol,List.getD_eq_getElem?_getD,hi] using h
    simp [evalSymbol,cellArray,List.getD_eq_getElem?_getD,hi,e]

/-- Restore literal tags at the leaves of one rule and split its marked
output into the correctly ordered child tuples. -/
theorem lift_step (f : B → A) (sec_ : A → B) (sec_ok : ∀ a, f (sec_ a) = a)
    (args : List (Tuple A)) (ts : List (Term A)) (vs : Tuple B)
    (nd : (vars ts).Nodup) (eq : vs.map (List.map f) = evalTerms args ts) :
    ∃ (as_ : List (Tuple B)) (us : List (Term B)), as_.map (List.map (List.map f)) = args ∧
      onTerms f us = ts ∧ evalTerms as_ us = vs := by
  classical
  obtain ⟨rows,hs,hv,hc⟩ := splitRows f args ts vs eq
  have keys : ((refs rows.flatten).map Prod.fst).Nodup := by
    rw [refsKeys]
    rw [←hs] at nd
    simpa [vars,List.map_flatten] using nd
  let cell := selectCell rows sec_ args
  have plain := select_plain f sec_ sec_ok args hc
  let tag : Chunk A B → Symbol B := fun c => match c.1 with
    | .inl a => .inl (c.2.headD (sec_ a))
    | .inr v => .inr v
  have parts (c : Chunk A B) (h : c∈rows.flatten) :
      onSym f (tag c) = c.1 ∧ evalSymbol (cellArray args cell) (tag c) = c.2 := by
    obtain ⟨s,w⟩ := c
    cases s with
    | inl a =>
      obtain ⟨b,e,he⟩ := List.map_eq_singleton_iff.mp (hc _ h)
      change w=[b] at e
      subst w
      exact ⟨congrArg Sum.inl he,rfl⟩
    | inr v =>
      exact ⟨rfl,(array_cell f args cell plain v).trans (select_here sec_ args keys h)⟩
  refine ⟨cellArray args cell,rows.map (List.map tag),array_plain f args cell plain,?_,?_⟩
  · rw [←hs]; unfold onTerms
    rw [List.map_map]; apply List.map_congr_left; intro r hr
    change (r.map tag).map (onSym f) = _
    rw [List.map_map]; apply List.map_congr_left; intro c hc'
    exact (parts _ (List.mem_flatten.mpr ⟨r,hr,hc'⟩)).1
  · rw [←hv]; unfold evalTerms
    rw [List.map_map]; apply List.map_congr_left; intro r hr
    change (r.map tag).flatMap (evalSymbol _) = _
    rw [List.flatMap_map]; apply List.flatMap_congr; intro c hc'
    exact (parts _ (List.mem_flatten.mpr ⟨r,hr,hc'⟩)).2

theorem lift_complete [Finite B] (G : Grammar A N) (wn : G.WellNested) (f : B → A)
    (sec_ : A → B) (sec_ok : ∀ a, f (sec_ a) = a) {n : N} {ws : Tuple A} (h : G.Derives n ws) :
    ∀ vs, vs.map (List.map f) = ws → (liftGrammar G f).Derives n vs := by
  refine Grammar.Derives.rec
    (motive_1 := fun n ws _ => ∀ vs, vs.map (List.map f) = ws → (liftGrammar G f).Derives n vs)
    (motive_2 := fun ns args _ => ∀ vs, vs.map (List.map (List.map f)) = args →
        List.Forall₂ (liftGrammar G f).Derives ns vs)
    ?_ ?_ ?_ h
  · intro p hp args _ ih vs he
    have nd := ((wn p hp).1.nodup_iff).mpr (bodyNodup _ _)
    obtain ⟨as_,us,ha,hu,hv⟩ := lift_step f sec_ sec_ok args p.terms vs nd he
    let q : Rule B N := ⟨p.head,p.body,us⟩
    have back : onRule f q = p := by cases p; simpa [q,onRule] using hu
    rw [←hv]; exact Grammar.Derives.step (G := liftGrammar G f) q (show onRule f q ∈ G.rules by rw [back]; exact hp) _ (ih as_ ha)
  · intro vs he; obtain rfl := List.map_eq_nil_iff.mp he; exact .nil
  · intro a w as_ ws _ _ ih ihs vs he
    cases vs with
    | nil => cases he
    | cons v vs => exact .cons (ih _ (List.cons.inj he).1) (ihs _ (List.cons.inj he).2)

theorem lift_language [Finite B] (G : Grammar A N) (wn : G.WellNested) (f : B → A)
    (sec_ : A → B) (sec_ok : ∀ a, f (sec_ a) = a) :
    (liftGrammar G f).language = List.map f ⁻¹' G.language := by
  ext w
  exact ⟨lift_sound G f,fun hw => lift_complete G wn f sec_ sec_ok hw [w] rfl⟩

theorem inverse_letters [Finite B] {L : Language A} (h : IsWellNestedMCFL L) (f : B → A)
    (sec_ : A → B) (sec_ok : ∀ a, f (sec_ a) = a) :
    IsWellNestedMCFL (List.map f ⁻¹' L) := by
  obtain ⟨n,G,wn,rfl⟩ := h
  exact ⟨n,liftGrammar G f,liftWN _ wn _,lift_language G wn f sec_ sec_ok⟩

end WNPlane
