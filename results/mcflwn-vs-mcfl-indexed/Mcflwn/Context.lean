import Mcflwn.Period
import WellNestedMCFG.NestedOrder

/-! A successful occurrence can be expanded in place. Its variables keep their
component order even if the rule has arbitrarily many children. -/
namespace Mcflwn

open WellNestedMCFG

abbrev Words := Tuple Letter
abbrev Args := List Words
abbrev Pattern (X : Type) := List (Letter ⊕ X)

variable {X Y : Type}

def names (p : Pattern X) : List X :=
  p.filterMap (fun s => match s with | .inl _ => none | .inr x => some x)

def plug (p : Pattern X) (f : X → Word) : Word :=
  p.flatMap (fun s => match s with | .inl l => [l] | .inr x => f x)

def sub (p : Pattern X) (f : X → Pattern Y) : Pattern Y :=
  p.flatMap (fun s => match s with | .inl l => [.inl l] | .inr x => f x)

@[simp] theorem names_append (p q : Pattern X) : names (p ++ q) = names p ++ names q :=
  List.filterMap_append

@[simp] theorem plug_append (p q : Pattern X) (f : X → Word) :
    plug (p ++ q) f = plug p f ++ plug q f := List.flatMap_append

theorem names_sub (p : Pattern X) (f : X → Pattern Y) :
    names (sub p f) = (names p).flatMap (fun x => names (f x)) := by
  induction p with
  | nil => rfl
  | cons s p ih =>
    cases s <;> simp [sub, names, List.filterMap_append] at ih ⊢ <;> exact ih

theorem plug_sub (p : Pattern X) (f : X → Pattern Y) (g : Y → Word) :
    plug (sub p f) g = plug p (fun x => plug (f x) g) := by
  induction p with
  | nil => rfl
  | cons s p ih =>
    cases s <;> simp [sub, plug, List.flatMap_append] at ih ⊢ <;> exact ih

theorem plug_congr {p : Pattern X} {f g : X → Word}
    (h : ∀ x ∈ names p, f x = g x) : plug p f = plug p g := by
  apply List.flatMap_congr
  rintro (l|x) hx
  · rfl
  · exact h x (List.mem_filterMap.mpr ⟨.inr x, hx, rfl⟩)

theorem infix_plug_of_mem_names {p : Pattern X} {x : X} (hx : x ∈ names p) (f : X → Word) :
    f x <:+: plug p f := by
  obtain ⟨s, hs, he⟩ := List.mem_filterMap.mp hx
  cases s with
  | inl => contradiction
  | inr y =>
    cases he
    obtain ⟨l,r,rfl⟩ := List.append_of_mem hs
    exact ⟨plug l f, plug r f, by simp [plug]⟩

def getWord (ws : Words) (j : ℕ) := ws.getD j []
def value (args : Args) (v : Variable) := getWord (args.getD v.1 []) v.2

theorem getD_eq_getElem {α : Type} {xs : List α} {i : ℕ} (h : i < xs.length) (z : α) :
    xs.getD i z = xs[i] := by simp [List.getD, h]

theorem map_getD_range {α : Type} (xs : List α) (z : α) :
    (List.range xs.length).map (fun j => xs.getD j z) = xs := by
  apply List.ext_getElem (by simp)
  intro i hi hj
  simp [hj]

theorem names_flatten (ts : List (Term Letter)) : names ts.flatten = vars ts := by
  unfold names vars
  congr 1
  funext x
  cases x <;> rfl

theorem names_sub_getD (p : Pattern ℕ) (ts : List (Term Letter)) (h : names p = List.range ts.length) :
    names (sub p (fun j => ts.getD j [])) = vars ts := by
  rw [names_sub, h, ← List.flatMap_map, map_getD_range, ← names_flatten, names, List.filterMap_flatten, List.flatMap_def]
  rfl

theorem plug_sub_getD (p : Pattern ℕ) (ts : List (Term Letter)) (args : Args) :
    plug (sub p (fun j => ts.getD j [])) (value args) =
      plug p (getWord (evalTerms args ts)) := by
  rw [plug_sub]
  apply plug_congr
  intro i _
  have hf (t : Term Letter) : plug t (value args) = t.flatMap (evalSymbol args) := by
    apply List.flatMap_congr
    rintro (l|v) _
    · rfl
    · cases v; rfl
  rw [hf]
  simp [List.getD, getWord, evalTerms]
  cases ts[i]? <;> rfl

variable {N : Type} {G : Grammar Letter N}

def Successful (G : Grammar Letter N) (A : N) (p : Pattern ℕ) : Prop :=
  names p = List.range (G.arity A) ∧
    ∀ ws, G.Derives A ws → plug p (getWord ws) ∈ G.language

theorem successful_start (G : Grammar Letter N) : Successful G G.start [.inr 0] := by
  refine ⟨by rw [G.start_arity]; rfl, ?_⟩
  intro ws h
  have hl := h.arity.trans G.start_arity
  obtain ⟨w,rfl⟩ := List.length_eq_one_iff.mp hl
  simpa [plug, getWord, Grammar.language] using h

theorem forall₂_set {body : List N} {args : Args} (ha : List.Forall₂ G.Derives body args)
    {i : ℕ} (hi : i < body.length) {ws : Words} (hw : G.Derives body[i] ws) :
    List.Forall₂ G.Derives body (args.set i ws) := by
  rw [List.forall₂_iff_get]
  refine ⟨by simpa using ha.length_eq, ?_⟩
  intro j hj hk
  change G.Derives body[j] (args.set i ws)[j]
  rw [List.getElem_set]
  split
  · subst j; exact hw
  · exact ha.get hj (by simpa using hk)

theorem value_set {args : Args} {i : ℕ} (hi : i < args.length) (ws : Words) (v : Variable) :
    value (args.set i ws) v = if v.1 = i then getWord ws v.2 else value args v := by
  simp only [value, List.getD, List.getElem?_set, hi, ↓reduceIte]
  by_cases h : v.1 = i
  · simp [h]
  · simp [h, Ne.symm h]

def child (p : Term Letter) (args : Args) (i : ℕ) : Pattern ℕ :=
  sub p (fun v => if v.1 = i then [.inr v.2] else (value args v).map Sum.inl)

theorem names_child (p : Term Letter) (args : Args) (i : ℕ) :
    names (child p args i) = ((names p).filter (fun v => v.1 == i)).map Prod.snd := by
  rw [child, names_sub]
  induction names p with
  | nil => rfl
  | cons v vs ih =>
    by_cases h : v.1 = i
    · simp [h, names] at ih ⊢
      exact ih
    · simp [h, names, List.filterMap_map] at ih ⊢
      exact ih

theorem plug_child (p : Term Letter) {args : Args} {i : ℕ} (hi : i < args.length) (ws : Words) :
    plug (child p args i) (getWord ws) = plug p (value (args.set i ws)) := by
  rw [child, plug_sub]
  apply plug_congr
  intro v _
  rw [value_set hi]
  split
  · simp [plug]
  · simp [plug, List.flatMap_map]

def expanded (p : Pattern ℕ) (r : Rule Letter N) :=
  sub p (fun j => r.terms.getD j [])

theorem names_expanded {p : Pattern ℕ} {r : Rule Letter N} (hr : r ∈ G.rules)
    (hp : Successful G r.head p) : names (expanded p r) = vars r.terms :=
  names_sub_getD _ _ (hp.1.trans (congrArg List.range (G.valid r hr).1.symm))

theorem plug_expanded_mem_language {p : Pattern ℕ} {r : Rule Letter N} (hr : r ∈ G.rules)
    (hp : Successful G r.head p) {args : Args} (ha : List.Forall₂ G.Derives r.body args) :
    plug (expanded p r) (value args) ∈ G.language := by
  rw [expanded, plug_sub_getD]
  exact hp.2 _ (.step r hr args ha)

theorem successful_child (hn : G.WellNested) {p : Pattern ℕ} {r : Rule Letter N} (hr : r ∈ G.rules)
    (hp : Successful G r.head p) {args : Args} (ha : List.Forall₂ G.Derives r.body args)
    {i : ℕ} (hi : i < r.body.length) : Successful G r.body[i] (child (expanded p r) args i) := by
  refine ⟨?_, ?_⟩
  · rw [names_child, names_expanded hr hp]
    exact (hn r hr).2.1 i hi
  · intro ws hw
    rw [plug_child _ (show i < args.length by rw [← ha.length_eq]; exact hi)]
    exact plug_expanded_mem_language hr hp (forall₂_set ha hi hw)

theorem plug_child_getWord (p : Term Letter) (args : Args) {i : ℕ} (hi : i < args.length) :
    plug (child p args i) (getWord args[i]) = plug p (value args) := by
  rw [plug_child _ hi, List.set_getElem_self hi]

theorem Successful.infix_plug {p : Pattern ℕ} {A : N} (hp : Successful G A p)
    {ws : Words} (hw : G.Derives A ws) {w : Word} (h : w ∈ ws) :
    w <:+: plug p (getWord ws) := by
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp h
  have hf := infix_plug_of_mem_names (p := p) (x := j) (by rw [hp.1, ← hw.arity]; exact List.mem_range.mpr hj)
    (getWord ws)
  simpa [getWord, hj] using hf

end Mcflwn
