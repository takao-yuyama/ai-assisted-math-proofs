import ThreeTreeTape
import WellNestedInsertion

/-! Outside contexts within finite linear multiple context-free derivations. The
grammar syntax and its language are those of WellNestedInsertion.Raw. -/

namespace WellNestedWordProblem.ThreeTree
namespace Grammar
open WellNestedWordProblem.WellNestedInsertion

abbrev Context (T : Type) := List (Sum T Nat)

def plug (c : Context T) (xs : Tuple T) : Word T :=
  c.flatMap (fun a => match a with | .inl t => [t] | .inr j => xs j)

def painted (c : Context T) (xs : Tuple T) : List (T×Bool) :=
  c.flatMap (fun a => match a with | .inl t => [(t,false)] | .inr j => (xs j).map (fun t => (t,true)))

def holes (c : Context T) : List Nat := c.filterMap (fun a => match a with | .inl _ => none | .inr j => some j)

theorem unpaint (c : Context T) (xs : Tuple T) : (painted c xs).map Prod.fst = plug c xs := by
  induction c with
  | nil => rfl
  | cons a c ih => cases a <;> simp [painted, plug, List.map_flatMap, List.map_map, Function.comp_def] at * <;> grind

def coord (π : Rule N T) (i : Nat) (s : Fin π.n) : List Nat :=
  (π.refs i).filterMap (fun r => if r.1=s then some r.2 else none)

theorem coord_mem (π : Rule N T) (i : Nat) (s : Fin π.n) (z : Nat) :
    z∈coord π i s ↔ (s,z)∈π.refs i := by
  simp only [coord, List.mem_filterMap]
  constructor
  · rintro ⟨⟨p,j⟩,hj,h⟩
    by_cases same : p=s <;> simp_all
  · intro h
    exact ⟨(s,z),h,by simp⟩

private theorem row_nodup {n : Nat} (s : Fin n) (l : List (Fin n × Nat)) (distinct : l.Nodup) :
    (l.filterMap (fun r => if r.1=s then some r.2 else none)).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ⟨fresh,rest⟩ := List.nodup_cons.mp distinct
    obtain ⟨p,j⟩ := a
    by_cases eq : p=s
    · subst p
      simp only [List.filterMap_cons, ite_true, List.nodup_cons]
      exact ⟨by
        intro h
        obtain ⟨⟨t,i⟩,hi,hit⟩ := List.mem_filterMap.mp h
        by_cases e : t=s <;> simp_all, ih rest⟩
    · simpa [eq] using ih rest

def refContext (args : Fin n → Tuple T) (s : Fin n) (r : Fin n × Nat) : Context T :=
  if r.1=s then [.inr r.2] else (args r.1 r.2).map .inl

def focus (π : Rule N T) (args : Fin π.n → Tuple T) (s : Fin π.n) (c : Context T) : Context T :=
  c.flatMap (fun a => match a with
    | .inl t => [.inl t]
    | .inr i => (π.refs i).flatMap (refContext args s))

def replace (args : Fin n → Tuple T) (s : Fin n) (new : Tuple T) : Fin n → Tuple T :=
  fun i => if i=s then new else args i

private theorem plug_ref (args : Fin n → Tuple T) (s : Fin n) (x : Tuple T) (r : Fin n × Nat) :
    plug (refContext args s r) x = replace args s x r.1 r.2 := by
  by_cases eq : r.1=s
  · simp [plug, refContext, replace, eq]
  · simp [plug, refContext, replace, eq, List.flatMap_map]

theorem plug_focus (π : Rule N T) (args : Fin π.n → Tuple T) (s : Fin π.n) (c : Context T) (x : Tuple T) :
    plug (focus π args s c) x = plug c (π.eval (replace args s x)) := by
  induction c with
  | nil => rfl
  | cons a c ih =>
    cases a with
    | inl t => exact congrArg (t :: ·) ih
    | inr i =>
      change plug (((π.refs i).flatMap _)++focus π args s c) x = _ ++ _
      have append (u v : Context T) : plug (u++v) x=plug u x++plug v x := by simp [plug]
      rw [append, ih]
      congr 1
      change ((π.refs i).flatMap _).flatMap _ = _
      rw [List.flatMap_assoc]
      exact congrArg ((π.refs i).flatMap ·) (funext (plug_ref args s x))

theorem focus_preserves (π : Rule N T) (args : Fin π.n → Tuple T) (s : Fin π.n) (c : Context T) :
    plug (focus π args s c) (args s) = plug c (π.eval args) := by
  rw [plug_focus]
  congr 2
  funext i
  by_cases eq : i=s <;> simp [replace, eq]

private theorem holes_ref (args : Fin n → Tuple T) (s : Fin n) (r : Fin n×Nat) :
    holes (refContext args s r) = if r.1=s then [r.2] else [] := by
  by_cases eq : r.1=s <;> simp [holes, refContext, eq, List.filterMap_map, Function.comp_def]

theorem holes_focus (π : Rule N T) (args : Fin π.n → Tuple T) (s : Fin π.n) (c : Context T) :
    holes (focus π args s c) = (holes c).flatMap (fun i => coord π i s) := by
  have row (l : List (Fin π.n × Nat)) : holes (l.flatMap (refContext args s)) =
      l.filterMap (fun r => if r.1=s then some r.2 else none) := by
    induction l with
    | nil => rfl
    | cons r l ih =>
      change holes (refContext args s r ++ l.flatMap (refContext args s)) = _
      have app (u v : Context T) : holes (u++v) = holes u++holes v := by simp only [holes,List.filterMap_append]
      rw [app, holes_ref, ih]
      by_cases eq : r.1=s <;> simp [eq]
  induction c with
  | nil => rfl
  | cons a c ih =>
    cases a with
    | inl t => exact ih
    | inr i =>
      change holes (((π.refs i).flatMap _)++_) = _ ++ _
      simp only [holes, List.filterMap_append]
      change holes ((π.refs i).flatMap _) ++ holes (focus π args s c) = _ ++ _
      rw [row, ih]; rfl

theorem focus_linear (π : Rule N T) (wf : π.Linear) (args : Fin π.n → Tuple T) (s : Fin π.n)
    (c : Context T) (safe : (holes c).Nodup) : (holes (focus π args s c)).Nodup := by
  rw [holes_focus]
  apply List.pairwise_flatMap.mpr
  refine ⟨fun i _ => row_nodup s _ (wf.1 i), safe.imp ?_⟩
  intro i j diff x hx y hy eq
  subst y
  exact wf.2 i j diff _ ((coord_mem π i s x).mp hx) ((coord_mem π j s x).mp hy)

def RuleBound (K : Nat) (π : Rule N T) : Prop := ∀ i, ∀ r ∈ π.refs i, r.2<K

theorem focus_bound (π : Rule N T) (bound : RuleBound K π) (args : Fin π.n → Tuple T)
    (s : Fin π.n) (c : Context T) : ∀ j∈holes (focus π args s c), j<K := by
  intro j hj
  rw [holes_focus] at hj
  obtain ⟨i,_,mem⟩ := List.mem_flatMap.mp hj
  exact bound i _ ((coord_mem π i s j).mp mem)

theorem hole_bound (c : Context T) (safe : (holes c).Nodup) (bound : ∀ j∈holes c, j<K) :
    (holes c).length≤K := by
  have h := safe.length_le_of_subset (l₂ := List.range K) (fun j hm => List.mem_range.mpr (bound j hm))
  simpa using h

def markWeight (f : T→Nat) (c : Context T) (xs : Tuple T) : Nat :=
  nsum (holes c) (fun j => nsum (xs j) f)

def Admits (rules : List (Rule N T)) (start : N) (c : Context T) (s : Slot N T) : Prop :=
  ∀ xs, Raw rules s xs → RawLanguage rules start (plug c xs)

theorem focus_admits {rules : List (Rule N T)} {start : N} {c : Context T}
    (π : Rule N T) (mem : π∈rules) (args : Fin π.n → Tuple T) (kids : ∀ i, Raw rules (π.child i) (args i))
    (s : Fin π.n) (ok : Admits rules start c (.name π.head)) :
    Admits rules start (focus π args s c) (π.child s) := by
  intro xs valid
  rw [plug_focus]
  apply ok
  apply Raw.prod π mem (replace args s xs)
  intro i
  by_cases eq : i=s
  · subst i; simpa [replace] using valid
  · simpa [replace,eq] using kids i

end Grammar
end WellNestedWordProblem.ThreeTree
