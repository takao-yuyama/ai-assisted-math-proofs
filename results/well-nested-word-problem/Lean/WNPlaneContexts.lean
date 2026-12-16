import WNPlaneLift
import KanazawaSalvati.Contribution

/-! Terminal and hole words for a one-hole context. The conservation equation
is checked on all additive weights of the individual hole components. -/
namespace WNPlane.Contexts
open WellNestedMCFG

variable {T A B C N : Type}

def mapWords (f : A→List B) (xs : Tuple A) : Tuple B := xs.map (List.flatMap f)
def size (m : A→ℕ) (xs : Tuple A) := WellNestedWordProblem.MCFG.value m xs.flatten

@[simp] theorem value_bind (f : A→List B) (m : B→ℕ) (w : List A) :
    WellNestedWordProblem.MCFG.value m (w.flatMap f)=WellNestedWordProblem.MCFG.value (fun t => WellNestedWordProblem.MCFG.value m (f t)) w := by
  induction w with | nil => rfl | cons a w ih => simp [ih]

@[simp] theorem size_map (f : A→List B) (m : B→ℕ) (xs : Tuple A) :
    size m (mapWords f xs)=size (fun s => WellNestedWordProblem.MCFG.value m (f s)) xs := by
  unfold size mapWords
  rw [WellNestedWordProblem.MCFG.Regroup.flatten_map_flatMap,value_bind]

theorem value_plus (a b : A→ℕ) (l : List A) : WellNestedWordProblem.MCFG.value (fun x => a x+b x) l=WellNestedWordProblem.MCFG.value a l+WellNestedWordProblem.MCFG.value b l := by
  induction l with | nil => rfl | cons x l ih => simp only [WellNestedWordProblem.MCFG.value_cons,ih]; omega

theorem map_comp (f : A→List B) (g : B→List C) (xs : Tuple A) :
    mapWords g (mapWords f xs)=mapWords (fun t => (f t).flatMap g) xs := by
  simp [mapWords,List.map_map,List.flatMap_assoc,Function.comp_def]

def block (f : T→List B) (ws : Tuple B) : T ⊕ ℕ → List B := Sum.elim f (fun i => ws.getD i [])
def plug (xs : Tuple (T⊕ℕ)) (ws : Tuple T) : Tuple T := mapWords (block (fun t => [t]) ws) xs
def mark (xs : Tuple T) : Tuple (T⊕ℕ) := mapWords (fun t => [.inl t]) xs
def slots (d : ℕ) : Tuple (T⊕ℕ) := (List.range d).map (fun i => [.inr i])

@[simp] theorem plug_mark (ws vs : Tuple T) : plug (mark ws) vs = ws := by
  rw [plug,mark,map_comp]; simp only [block,Sum.elim_inl,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  change ws.map (List.flatMap fun t => [t])=ws
  have h : (List.flatMap (fun t : T => [t]))=id := funext fun w => by simp
  simp [h]

theorem slots_act (f : T→List B) (n : ℕ) (xs : Tuple B) (len : xs.length=n) :
    mapWords (block f xs) (slots n)=xs := by
  subst n
  simpa [slots,mapWords,block,List.map_map,Function.comp_def] using WellNestedWordProblem.MCFG.map_getD_range xs []

def vweight (v : ℕ→ℕ) : T⊕ℕ → ℕ := Sum.elim (fun _ => 0) v
def tweight (f : T→ℕ) : T⊕ℕ → ℕ := Sum.elim f (fun _ => 0)

@[simp] theorem zero_value (l : List A) : WellNestedWordProblem.MCFG.value (fun _ : A => (0 : ℕ)) l=0 := by induction l <;> simp [*]

@[simp] theorem vmark (v : ℕ→ℕ) (xs : Tuple T) : size (vweight v) (mark xs)=0 := by
  rw [mark,size_map]
  change size (fun _ : T => 0) xs=0
  exact zero_value _

theorem slots_weight (d : ℕ) (v : ℕ→ℕ) : size (vweight (T := T) v) (slots d)=WellNestedWordProblem.MCFG.value v (List.range d) := by
  simp [size,slots,vweight,List.map_map,Function.comp_def,WellNestedWordProblem.MCFG.value]

structure Ctx (G : Grammar T N) (a b : N) where
  terms : Tuple (T⊕ℕ)
  length : terms.length=G.arity b
  conserved : ∀ v : ℕ→ℕ, size (vweight v) terms=WellNestedWordProblem.MCFG.value v (List.range (G.arity a))
  generate : ∀ ws, G.Derives a ws → G.Derives b (plug terms ws)

theorem act_size {G : Grammar T N} {a b : N} (F : Ctx G a b)
    (f : T→List B) (m : B→ℕ) (ws : Tuple B) (hlen : ws.length=G.arity a) :
    size m (mapWords (block f ws) F.terms)=
      size (tweight (fun t => WellNestedWordProblem.MCFG.value m (f t))) F.terms + size m ws := by
  rw [size_map]
  let v (i : ℕ) := WellNestedWordProblem.MCFG.value m (ws.getD i [])
  have split : (fun s => WellNestedWordProblem.MCFG.value m (block f ws s)) =
      fun s => tweight (fun t => WellNestedWordProblem.MCFG.value m (f t)) s + vweight v s := by
    funext s; cases s <;> simp [tweight,vweight,block,v]
  rw [split,size,value_plus]
  have h := F.conserved v
  change WellNestedWordProblem.MCFG.value _ _ = _ at h
  rw [h,←hlen]
  congr 1
  have printed := congrArg (List.map (WellNestedWordProblem.MCFG.value m)) (WellNestedWordProblem.MCFG.map_getD_range ws [])
  change (List.map (fun i => WellNestedWordProblem.MCFG.value m (ws.getD i [])) (List.range ws.length)).sum = _
  rw [show size m ws = (ws.map (WellNestedWordProblem.MCFG.value m)).sum from WellNestedWordProblem.MCFG.value_flatten m ws]
  simpa only [List.map_map,Function.comp_def] using congrArg List.sum printed

def identity (G : Grammar T N) (a : N) : Ctx G a a where
  terms := slots (G.arity a)
  length := by simp [slots]
  conserved := slots_weight _
  generate ws hd := by rw [plug,slots_act _ _ _ hd.arity]; exact hd

private theorem subst_act (F : Tuple (T⊕ℕ)) (f : T→List B) (args : Tuple B) (h : B→List C) :
    mapWords h (mapWords (block f args) F)=mapWords (block (fun t => (f t).flatMap h) (mapWords h args)) F := by
  rw [map_comp]
  congr 1; funext s; cases s with
  | inl t => rfl
  | inr i => exact (getD_map (List.flatMap h) args i []).symm

def compose {G : Grammar T N} {a b c : N} (O : Ctx G b c) (I : Ctx G a b) : Ctx G a c where
  terms := mapWords (block (fun t => [Sum.inl t]) I.terms) O.terms
  length := by simpa [mapWords] using O.length
  conserved v := by
    rw [act_size O _ _ I.terms I.length,I.conserved]
    have zero : tweight (fun t : T => WellNestedWordProblem.MCFG.value (vweight v) [Sum.inl t]) = fun _ => 0 := by funext s; cases s <;> rfl
    rw [zero,show size (fun _ => 0) O.terms=0 from zero_value _,Nat.zero_add]
  generate ws hd := by
    have h := O.generate _ (I.generate _ hd)
    unfold plug
    rw [subst_act]
    exact h

/-- For a parent rule, keep the siblings fixed and leave one selected
child as a hole. Propagation through a derivation uses composition. -/
private theorem rel_append {R : A→B→Prop} {a b c d} (u : List.Forall₂ R a b) (v : List.Forall₂ R c d) : List.Forall₂ R (a++c) (b++d) := by
  induction u with | nil => exact v | cons h _ ih => exact .cons h ih

theorem frame_action (p : Rule T N) (l r : List (Tuple T)) (k : ℕ) (ws : Tuple T) (width : ws.length=k) :
    plug (evalTerms (l.map mark ++ slots k::r.map mark) (subRule (fun t : T => [(Sum.inl t : T⊕ℕ)]) p).terms) ws =
      evalTerms (l++ws::r) p.terms := by
    let args := l.map mark ++ slots (T := T) k::r.map mark
    let lifted := subRule (fun t : T => [(Sum.inl t : T⊕ℕ)]) p
    have mapped : args.map (mapWords (block (fun t => [t]) ws))=l++ws::r := by
      have side (u : List (Tuple T)) : (u.map mark).map (mapWords (block (fun t => [t]) ws))=u := by
        induction u with | nil => rfl | cons a u ih => exact congrArg₂ List.cons (plug_mark a ws) ih
      simp only [args,List.map_append,List.map_cons,side,slots_act _ _ _ width]
    let h := block (fun t => [t]) ws
    have e := evalSub h args lifted.terms
    change mapWords h (evalTerms args lifted.terms) = _
    rw [show mapWords h (evalTerms args lifted.terms) = evalTerms (args.map (mapWords h)) (subTerms h lifted.terms) from e.symm,mapped]
    have orig : subTerms h lifted.terms = p.terms := by
      unfold subTerms; dsimp only [lifted,subRule,subTerms]
      simp only [List.map_map]
      conv_rhs => rw [←List.map_id p.terms]
      apply List.map_congr_left
      intro t _
      change (t.flatMap _).flatMap _ = t
      rw [List.flatMap_assoc]
      have id_ (s : Symbol T) : (sub (fun t : T => [(Sum.inl t : T⊕ℕ)]) s).flatMap (sub h)=[s] := by cases s <;> rfl
      simp [id_]
    rw [orig]

def frame {G : Grammar T N} (wn : G.WellNested) (p : Rule T N) (hp : p ∈ G.rules)
    (ls rs : List N) (a : N) (shape : p.body=ls++a::rs)
    (l r : List (Tuple T)) (hl : List.Forall₂ G.Derives ls l) (hr : List.Forall₂ G.Derives rs r) :
    Ctx G a p.head := by
  let args := l.map mark ++ slots (T := T) (G.arity a)::r.map mark
  let lifted := subRule (fun t : T => [(Sum.inl t : T⊕ℕ)]) p
  refine ⟨evalTerms args lifted.terms,?_,?_,?_⟩
  · simpa [lifted,subRule,evalTerms,subTerms] using (G.valid p hp).1
  · intro v
    have wf : List.Forall₂ (fun n (xs : Tuple (T⊕ℕ)) => xs.length=G.arity n) p.body args := by
      rw [shape]
      have side {ns : List N} {as_ : List (Tuple T)} (h : List.Forall₂ G.Derives ns as_) :
          List.Forall₂ (fun n (xs : Tuple (T⊕ℕ)) => xs.length=G.arity n) ns (as_.map mark) := by
        induction h with | nil => exact .nil | cons hd _ ih => exact .cons (by simpa [mark,mapWords] using hd.arity) ih
      exact rel_append (side hl) (.cons (by simp [slots]) (side hr))
    have he := WellNestedWordProblem.MCFG.terminal_contribution_formula (vweight v) G.arity lifted args
      (show (vars lifted.terms).Perm _ by simpa only [lifted,subRule,subVars] using (wn p hp).1) wf
    have quiet (xs : List (Tuple T)) : WellNestedWordProblem.MCFG.value (vweight v) (xs.map mark).flatten.flatten=0 := by
      induction xs with | nil => rfl | cons a xs ih => simpa only [List.map_cons,List.flatten_cons,List.flatten_append,WellNestedWordProblem.MCFG.value_append,ih,Nat.add_zero] using (show WellNestedWordProblem.MCFG.value (vweight v) (mark a).flatten=0 from vmark v a)
    have lit : WellNestedWordProblem.MCFG.value (vweight v) (terminals lifted.terms)=0 := by
      change WellNestedWordProblem.MCFG.value _ (terminals (subTerms _ p.terms))=0
      unfold terminals subTerms
      rw [WellNestedWordProblem.MCFG.Regroup.flatten_map_flatMap]
      induction p.terms.flatten with
      | nil => rfl
      | cons s ss ih => cases s <;> simpa [sub,vweight] using ih
    change WellNestedWordProblem.MCFG.value _ _ = _
    rw [he,lit,Nat.zero_add]
    simp only [args,List.flatten_append,List.flatten_cons,WellNestedWordProblem.MCFG.value_append,quiet]
    simpa [size] using slots_weight (T := T) (G.arity a) v
  · intro ws hd
    have kids : List.Forall₂ G.Derives p.body (l++ws::r) := shape ▸ rel_append hl (.cons hd hr)
    have step := Grammar.Derives.step p hp _ kids
    exact (frame_action p l r (G.arity a) ws hd.arity).symm ▸ step

theorem compose_act {G : Grammar T N} {a b c : N} (O : Ctx G b c) (I : Ctx G a b) (ws : Tuple T) :
    plug (compose O I).terms ws = plug O.terms (plug I.terms ws) := by
  unfold compose plug; rw [subst_act]; rfl

theorem plug_size {G : Grammar T N} {a b : N} (F : Ctx G a b) (m : T→ℕ) (ws : Tuple T) (hlen : ws.length=G.arity a) :
    size m (plug F.terms ws)=size (tweight m) F.terms+size m ws := by
  simpa [plug] using act_size F (fun t => [t]) m ws hlen

end WNPlane.Contexts
