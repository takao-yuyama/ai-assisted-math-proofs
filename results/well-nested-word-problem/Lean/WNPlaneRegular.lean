import WNPlaneMap
import KanazawaSalvati.Restriction

/-! A finite-index congruence on words can be read component by component
without modifying the variable order of a grammar. -/
namespace WNPlane
open WellNestedMCFG

variable {A N S : Type*} (G : Grammar A N)

abbrev Decoration (arity : N → ℕ) (S : Type*) := Σ n : N, Fin (arity n) → S
abbrev DecorName (arity : N → ℕ) (S : Type*) := Option (Decoration arity S)

def decorArity (x : DecorName G.arity S) : ℕ := x.elim 1 (fun y => G.arity y.1)
def label (m : List A→S) (n : N) (ws : Tuple A) : DecorName G.arity S :=
  some ⟨n,fun i => m (ws.getD i.val [])⟩

def labelRule (m : List A→S) (p : Rule A N) (args : List (Tuple A)) : Rule A (DecorName G.arity S) :=
  ⟨label G m p.head (evalTerms args p.terms),List.zipWith (label G m) p.body args,p.terms⟩

def finishRule (pf : Fin (G.arity G.start)→S) : Rule A (DecorName G.arity S) :=
  ⟨none,[some ⟨G.start,pf⟩],[[.inr (0,0)]]⟩

def startIdx : Fin (G.arity G.start) := ⟨0,G.arity_pos _⟩

def readRules (m : List A→S) (accept : S→Prop) : Set (Rule A (DecorName G.arity S)) :=
  {q | (∃ p∈G.rules, ∃ args, List.Forall₂ G.Derives p.body args ∧ q = labelRule G m p args)
       ∨ (∃ pf, accept (pf (startIdx G)) ∧ q = finishRule G pf)}

theorem label_lengths (m : List A→S) {ns : List N} {args : List (Tuple A)}
    (h : List.Forall₂ G.Derives ns args) :
    (ns.zipWith (label G m) args).map (decorArity G) = ns.map G.arity := by
  induction h with
  | nil => rfl
  | cons _ _ ih => exact congrArg (List.cons _) ih

theorem label_bv (m : List A→S) {ns : List N} {args : List (Tuple A)}
    (h : List.Forall₂ G.Derives ns args) :
    bodyVariables (decorArity G) (ns.zipWith (label G m) args) = bodyVariables G.arity ns := by
  rw [WellNestedWordProblem.MCFG.bodyVariables_numbered,WellNestedWordProblem.MCFG.bodyVariables_numbered,label_lengths G m h]

theorem readRules_finite [Finite N] [Finite S] (m : List A→S) (accept : S→Prop) :
    (readRules G m accept).Finite := by
  classical
  let old (n : DecorName G.arity S) := n.elim G.start Sigma.fst
  have project {ns : List N} {args : List (Tuple A)} (h : List.Forall₂ G.Derives ns args) :
      (ns.zipWith (label G m) args).map old = ns := by
    induction h with | nil => rfl | cons _ _ ih => exact congrArg (List.cons _) ih
  have fiber (p : Rule A N) : {q : Rule A (DecorName G.arity S) | q.mapNames old = p}.Finite := by
    apply (((Set.finite_univ (α := DecorName G.arity S)).prod
      (list_fiber (f := old) (fun _ => Set.toFinite _) p.body)).image
        (fun z => Rule.mk z.1 z.2 p.terms)).subset
    rintro ⟨n,ns,ts⟩ h
    obtain ⟨_,hb,ht⟩ := Rule.mk.inj h
    exact ⟨(n,ns),⟨Set.mem_univ _,hb⟩,by cases ht; rfl⟩
  apply ((G.rules_finite.biUnion (fun p _ => fiber p)).union (Set.finite_range (finishRule G (S := S)))).subset
  rintro q (⟨p,hp,args,hs,rfl⟩ | ⟨pf,_,rfl⟩)
  · left; apply Set.mem_iUnion₂.mpr; refine ⟨p,hp,?_⟩
    change (labelRule G m p args).mapNames old = p
    cases p; simp [labelRule,Rule.mapNames,old,label,project hs]
  · exact Or.inr ⟨pf,rfl⟩

theorem finish_bv (pf : Fin (G.arity G.start)→S) :
    bodyVariables (decorArity G) (finishRule G pf).body = [(0,0)] := by
  simp [bodyVariables,finishRule,decorArity,G.start_arity,List.zipIdx_cons]

noncomputable def regularGrammar [Finite N] [Finite S] (m : List A→S) (accept : S→Prop) :
    Grammar A (DecorName G.arity S) where
  arity := decorArity G
  arity_pos := by intro n; cases n with | none => exact Nat.zero_lt_one | some n => exact G.arity_pos _
  start := none
  start_arity := rfl
  rules := readRules G m accept
  rules_finite := readRules_finite _ _ _
  valid := by
    rintro q (⟨p,hp,args,hs,rfl⟩ | ⟨pf,_,rfl⟩)
    · exact ⟨(G.valid p hp).1,by change (vars p.terms).Subperm _; rw [show (labelRule G m p args).body=p.body.zipWith (label G m) args from rfl,label_bv G m hs]; exact (G.valid p hp).2⟩
    · exact ⟨rfl,by rw [finish_bv]; exact List.Subperm.refl _⟩

theorem regularWN [Finite N] [Finite S] (wn : G.WellNested) (m : List A→S) (accept : S→Prop) :
    (regularGrammar G m accept).WellNested := by
  rintro q (⟨p,hp,args,hs,rfl⟩ | ⟨pf,_,rfl⟩)
  · have h := wn p hp
    constructor
    · change (vars p.terms).Perm (bodyVariables (decorArity G) _)
      rw [show (labelRule G m p args).body=p.body.zipWith (label G m) args from rfl,label_bv G m hs]
      exact h.1
    constructor
    · intro i hi
      have eq := label_lengths G m hs
      have hlen := congrArg List.length eq
      simp only [List.length_map] at hlen
      have hi' : i < p.body.length := hlen ▸ hi
      change i < (p.body.zipWith (label G m) args).length at hi
      have he := List.getElem_of_eq eq (i := i) (by simpa only [List.length_map] using hi)
      simp only [List.getElem_map] at he
      exact (h.2.1 i hi').trans (congrArg List.range he.symm)
    · exact h.2.2
  · constructor
    · change (vars (finishRule G pf).terms).Perm (bodyVariables (decorArity G) _)
      rw [finish_bv]; exact List.Perm.refl _
    constructor
    · intro i hi
      have iz : i=0 := by change i<1 at hi; omega
      subst i; simp [regularGrammar,finishRule,decorArity,vars,G.start_arity]
    · intro _ _ _ _ _ _ _ _ _ h
      have absurd := h.length_le
      change 4≤1 at absurd
      omega

theorem regular_forward [Finite N] [Finite S] (m : List A→S) (accept : S→Prop)
    {n : N} {ws : Tuple A} (h : G.Derives n ws) :
    (regularGrammar G m accept).Derives (label G m n ws) ws := by
  refine Grammar.Derives.rec
    (motive_1 := fun n ws _ => (regularGrammar G m accept).Derives (label G m n ws) ws)
    (motive_2 := fun ns args _ => List.Forall₂ (regularGrammar G m accept).Derives (ns.zipWith (label G m) args) args)
    ?_ .nil (fun _ _ x xs => .cons x xs) h
  intro p hp args hs ih
  exact Grammar.Derives.step (G := regularGrammar G m accept) (labelRule G m p args)
    (Or.inl ⟨p,hp,args,hs,rfl⟩) _ ih

/-- Substituting child tuples with the same component summaries preserves
every resulting component summary. -/
theorem term_summaries (m : List A→S)
    (cat : ∀ u u' v v', m u=m u' → m v=m v' → m (u++v)=m (u'++v'))
    (xs ys : List (Tuple A)) (equal : xs.map (List.map m)=ys.map (List.map m))
    (ts : List (Term A)) :
    (evalTerms xs ts).map m=(evalTerms ys ts).map m := by
  simp only [evalTerms,List.map_map]
  apply List.map_congr_left
  intro t ht
  clear ht
  induction t with
  | nil => rfl
  | cons s t ih =>
    apply cat _ _ _ _ ?_ ih
    cases s with
    | inl a => rfl
    | inr v =>
      obtain ⟨i,j⟩ := v
      have e := congrArg (fun as_ : List (List S) => (as_.getD i []).getD j (m [])) equal
      simpa only [evalSymbol,←show (List.map m []) = ([] : List S) from rfl,getD_map] using e

def Sem (m : List A→S) (accept : S→Prop) : DecorName G.arity S → Tuple A → Prop
  | none,ws => ∃ w, ws=[w] ∧ G.Derives G.start [w] ∧ accept (m w)
  | some y,ws => G.Derives y.1 ws ∧ ∀ i : Fin (G.arity y.1), m (ws.getD i.val []) = y.2 i

theorem args_sem (m : List A→S) (accept : S→Prop) {ns : List N} {xs ys : List (Tuple A)}
    (hx : List.Forall₂ G.Derives ns xs)
    (hy : List.Forall₂ (Sem G m accept) (ns.zipWith (label G m) xs) ys) :
    List.Forall₂ G.Derives ns ys ∧ ys.map (List.map m) = xs.map (List.map m) := by
  induction hx generalizing ys with
  | nil => cases hy; exact ⟨.nil,rfl⟩
  | @cons n x ns xs hx hxs ih =>
    cases hy with
    | @cons _ y _ ys hy hys =>
      obtain ⟨hd,eq⟩ : G.Derives n y ∧ ∀i : Fin (G.arity n), m (y.getD i.val []) = m (x.getD i.val []) := hy
      obtain ⟨ht,he⟩ := ih hys
      refine ⟨.cons hd ht,congrArg₂ List.cons ?_ he⟩
      apply List.ext_getElem (by simp [hx.arity,hd.arity])
      intro i hi hj
      have h1 : i < y.length := by simpa using hi
      have h2 : i < x.length := by simpa using hj
      simpa [List.getD_eq_getElem?_getD,h1,h2] using eq ⟨i,hd.arity ▸ h1⟩

theorem regular_sound [Finite N] [Finite S] (m : List A→S)
    (cat : ∀ u u' v v', m u=m u' → m v=m v' → m (u++v)=m (u'++v'))
    (accept : S→Prop) {name : DecorName G.arity S} {ws : Tuple A}
    (h : (regularGrammar G m accept).Derives name ws) : Sem G m accept name ws := by
  refine Grammar.Derives.rec
    (motive_1 := fun n ws _ => Sem G m accept n ws)
    (motive_2 := fun ns args _ => List.Forall₂ (Sem G m accept) ns args)
    ?_ .nil (fun _ _ a b => .cons a b) h
  rintro q (⟨p,hp,xs,hxs,rfl⟩ | ⟨pf,acc,rfl⟩) args _ ih
  · obtain ⟨hs,he⟩ := args_sem G m accept hxs ih
    refine ⟨Grammar.Derives.step p hp _ hs,?_⟩
    intro i
    have ee := congrArg (fun ys : List S => ys.getD i.val (m [])) (term_summaries m cat _ _ he p.terms)
    change m ((evalTerms args p.terms).getD i.val []) = m ((evalTerms xs p.terms).getD i.val [])
    simpa only [getD_map] using ee
  · cases ih with
    | cons h t =>
      cases t
      obtain ⟨hd,eq⟩ : G.Derives G.start _ ∧ _ := h
      have len := hd.arity.trans G.start_arity
      obtain ⟨w,rfl⟩ := List.length_eq_one_iff.mp len
      exact ⟨w,by simp [finishRule,evalTerms,evalSymbol],hd,(eq (startIdx G)) ▸ acc⟩

theorem regular_language [Finite N] [Finite S] (m : List A→S)
    (cat : ∀ u u' v v', m u=m u' → m v=m v' → m (u++v)=m (u'++v'))
    (accept : S→Prop) : {w | w∈G.language ∧ accept (m w)}=(regularGrammar G m accept).language := by
  let R := regularGrammar G m accept
  ext w
  constructor
  · rintro ⟨hw,ac⟩
    let pf := fun i : Fin (G.arity G.start) => m (([w] : Tuple A).getD i.val [])
    have hpf : accept (pf (startIdx G)) := ac
    have mem : finishRule G pf ∈ R.rules := Or.inr ⟨pf,hpf,rfl⟩
    have child := regular_forward G m accept hw
    have r := Grammar.Derives.step (G := R) (finishRule G pf) mem [[w]] (.cons child .nil)
    change R.Derives none [w]
    simpa [finishRule,evalTerms,evalSymbol] using r
  · intro hw
    obtain ⟨v,eq,hd,hv⟩ := regular_sound G m cat accept hw
    cases (List.singleton_inj.mp eq)
    exact ⟨hd,hv⟩

theorem regular_closed {L : Language A} (h : IsWellNestedMCFL L) [Finite S]
    (m : List A→S) (cat : ∀ u u' v v', m u=m u' → m v=m v' → m (u++v)=m (u'++v'))
    (accept : S→Prop) : IsWellNestedMCFL {w | w∈L ∧ accept (m w)} := by
  obtain ⟨n,G,wn,rfl⟩ := h
  rw [regular_language G m cat accept]
  exact WellNestedWordProblem.MCFG.isWellNestedMCFL_of_finite_grammar _ (regularWN G wn m accept)

end WNPlane
