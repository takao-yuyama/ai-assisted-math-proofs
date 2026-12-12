import NilpotentRegister.Program
import Mathlib.Data.Set.Finite.List
import Mathlib.Tactic

/-! Finite control with an explicit finite set of edges, and compilation of regular programs. -/

namespace NilpotentRegister

open Program Relation

/-- A finite graph of labeled transitions with an initial state and a set of final states. -/
structure FiniteControl (A : Type) where
  State : Type
  Edge : Type
  finiteState : Fintype State
  finiteEdge : Fintype Edge
  start : State
  final : State → Bool
  source : Edge → State
  target : Edge → State
  label : Edge → A

namespace FiniteControl

def Step (m : FiniteControl A) (action : A → Rel S) : Rel (m.State × S) :=
  fun s t => ∃ e, m.source e = s.1 ∧ m.target e = t.1 ∧ action (m.label e) s.2 t.2

def Runs (m : FiniteControl A) (action : A → Rel S) : Rel S :=
  fun s t => ∃ q, m.final q = true ∧ ReflTransGen (m.Step action) (m.start, s) (q, t)

end FiniteControl

namespace Program

/-- One small step of execution, with the list of programs still to execute as control state. -/
private def next : List (Code A) → List (Option A × List (Code A))
  | [] => []
  | .zero :: _ => []
  | .epsilon :: k => [(none, k)]
  | .char a :: k => [(some a, k)]
  | .plus p q :: k => [(none, p :: k), (none, q :: k)]
  | .comp p q :: k => [(none, p :: q :: k)]
  | .star p :: k => [(none, k), (none, p :: .star p :: k)]

private def fragment (p : Code A) (k : List (Code A)) : List (List (Code A)) :=
  (p :: k) :: match p with
  | .zero | .epsilon | .char _ => []
  | .plus p q => fragment p k ++ fragment q k
  | .comp p q => fragment p (q :: k) ++ fragment q k
  | .star p => fragment p (.star p :: k)

private theorem mem_fragment (p : Code A) (k : List (Code A)) :
    p :: k ∈ fragment p k := by
  rw [fragment.eq_def]
  exact List.mem_cons_self

private theorem next_mem_fragment {p : Code A} {k s t : List (Code A)} {l : Option A}
    (hs : s ∈ fragment p k) (h : (l, t) ∈ next s) : t ∈ fragment p k ∨ t = k := by
  induction p generalizing k s with
  | zero => simp [fragment] at hs; subst s; simp [next] at h
  | epsilon =>
    simp [fragment] at hs
    subst s
    simp [next] at h
    exact Or.inr h.2
  | char a =>
    simp [fragment] at hs
    subst s
    simp [next] at h
    exact Or.inr h.2
  | plus p q hp hq =>
    simp only [fragment, List.mem_cons, List.mem_append] at hs ⊢
    rcases hs with rfl | hs | hs
    · simp only [next, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
      rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact Or.inl (Or.inr (Or.inl (mem_fragment _ _)))
      · exact Or.inl (Or.inr (Or.inr (mem_fragment _ _)))
    · exact (hp hs h).imp (fun ht => Or.inr (Or.inl ht)) id
    · exact (hq hs h).imp (fun ht => Or.inr (Or.inr ht)) id
  | comp p q hp hq =>
    simp only [fragment, List.mem_cons, List.mem_append] at hs ⊢
    rcases hs with rfl | hs | hs
    · simp only [next, List.mem_singleton, Prod.mk.injEq] at h
      obtain ⟨_, rfl⟩ := h
      exact Or.inl (Or.inr (Or.inl (mem_fragment _ _)))
    · rcases hp hs h with ht | rfl
      · exact Or.inl (Or.inr (Or.inl ht))
      · exact Or.inl (Or.inr (Or.inr (mem_fragment _ _)))
    · exact (hq hs h).imp (fun ht => Or.inr (Or.inr ht)) id
  | star p hp =>
    simp only [fragment, List.mem_cons] at hs ⊢
    rcases hs with rfl | hs
    · simp only [next, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
      rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact Or.inr rfl
      · exact Or.inl (Or.inr (mem_fragment _ _))
    · rcases hp hs h with ht | rfl
      · exact Or.inl (Or.inr ht)
      · exact Or.inl (Or.inl rfl)

private def SmallStep (action : A → Rel S) : Rel (List (Code A) × S) :=
  fun s t => ∃ l, (l, t.1) ∈ next s.1 ∧ (l.elim Eq action) s.2 t.2

private def EvalList (action : A → Rel S) : List (Code A) → Rel S
  | [] => Eq
  | p :: k => Relation.Comp (Eval action p) (EvalList action k)

private theorem evalList_of_smallStep {action : A → Rel S} {s t : List (Code A) × S} {z : S}
    (h : SmallStep action s t) (hz : EvalList action t.1 t.2 z) :
    EvalList action s.1 s.2 z := by
  obtain ⟨k, x⟩ := s
  obtain ⟨l, y⟩ := t
  obtain ⟨a, ha, hxy⟩ := h
  cases k with
  | nil => simp [next] at ha
  | cons p k =>
    cases p with
    | zero => simp [next] at ha
    | epsilon =>
      simp [next] at ha
      rcases ha with ⟨rfl, rfl⟩
      exact ⟨y, hxy, hz⟩
    | char b =>
      simp [next] at ha
      rcases ha with ⟨rfl, rfl⟩
      exact ⟨y, hxy, hz⟩
    | plus p q =>
      simp only [next, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at ha
      rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · obtain rfl : x = y := hxy
        obtain ⟨u, hu, hv⟩ := hz
        exact ⟨u, Or.inl hu, hv⟩
      · obtain rfl : x = y := hxy
        obtain ⟨u, hu, hv⟩ := hz
        exact ⟨u, Or.inr hu, hv⟩
    | comp p q =>
      simp only [next, List.mem_singleton, Prod.mk.injEq] at ha
      rcases ha with ⟨rfl, rfl⟩
      obtain rfl : x = y := hxy
      obtain ⟨u, hu, v, hv, hz⟩ := hz
      exact ⟨v, ⟨u, hu, hv⟩, hz⟩
    | star p =>
      simp only [next, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at ha
      rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · obtain rfl : x = y := hxy
        exact ⟨_, ReflTransGen.refl, hz⟩
      · obtain rfl : x = y := hxy
        obtain ⟨u, hu, v, hv, hz⟩ := hz
        exact ⟨v, hv.head hu, hz⟩

private theorem reaches_of_eval {action : A → Rel S} {s t : S}
    (p : Code A) (k : List (Code A)) (h : Eval action p s t) :
    ReflTransGen (SmallStep action) (p :: k, s) (k, t) := by
  induction p generalizing k s t with
  | zero => exact False.elim h
  | epsilon =>
    obtain rfl : s = t := h
    exact .single ⟨none, by simp [next], rfl⟩
  | char a => exact .single ⟨some a, by simp [next], h⟩
  | plus p q hp hq =>
    rcases h with h | h
    · have hm : SmallStep action (.plus p q :: k, s) (p :: k, s) :=
        ⟨none, by simp [next], rfl⟩
      exact (hp k h).head hm
    · have hm : SmallStep action (.plus p q :: k, s) (q :: k, s) :=
        ⟨none, by simp [next], rfl⟩
      exact (hq k h).head hm
  | comp p q hp hq =>
    obtain ⟨u, hu, hv⟩ := h
    have hm : SmallStep action (.comp p q :: k, s) (p :: q :: k, s) :=
      ⟨none, by simp [next], rfl⟩
    exact ((hp (q :: k) hu).trans (hq k hv)).head hm
  | star p hp =>
    change ReflTransGen (Eval action p) s t at h
    have loop : ReflTransGen (SmallStep action) (.star p :: k, s) (.star p :: k, t) := by
      induction h with
      | refl => exact .refl
      | @tail u v _ huv ih =>
        have hm : SmallStep action (.star p :: k, u) (p :: .star p :: k, u) :=
          ⟨none, by simp [next], rfl⟩
        exact ih.trans ((hp (.star p :: k) huv).head hm)
    exact loop.tail ⟨none, by simp [next], rfl⟩

private def controls (p : Code A) : List (List (Code A)) := [] :: fragment p []

private theorem next_mem_controls {p : Code A} {s t : List (Code A)} {l : Option A}
    (hs : s ∈ controls p) (h : (l, t) ∈ next s) : t ∈ controls p := by
  rcases List.mem_cons.mp hs with rfl | hs
  · simp [next] at h
  · exact List.mem_cons.mpr ((next_mem_fragment hs h).symm)

private def edges (p : Code A) : List (List (Code A) × (Option A × List (Code A))) :=
  (controls p).flatMap fun s => (next s).map (s, ·)

private theorem mem_edges {p : Code A} {s t : List (Code A)} {l : Option A} :
    (s, l, t) ∈ edges p ↔ s ∈ controls p ∧ (l, t) ∈ next s := by
  simp [edges, List.mem_flatMap, List.mem_map, and_left_comm]

@[instance_reducible]
private noncomputable def fintypeOfList (xs : List A) : Fintype {x // x ∈ xs} := by
  classical
  have h : {x | x ∈ xs} = (xs.toFinset : Set A) := by ext x; simp
  have hf : ({x | x ∈ xs} : Set A).Finite := by rw [h]; exact xs.toFinset.finite_toSet
  exact hf.fintype

/-- Compile a regular program to an explicit finite graph. Extra control edges use the given
identity action. -/
noncomputable def toFiniteControl (nop : A) (p : Code A) : FiniteControl A where
  State := {s // s ∈ controls p}
  Edge := {e // e ∈ edges p}
  finiteState := fintypeOfList _
  finiteEdge := fintypeOfList _
  start := ⟨[p], List.mem_cons_of_mem _ (mem_fragment p [])⟩
  final s := s.val.isEmpty
  source e := ⟨e.val.1, (mem_edges.mp e.property).1⟩
  target e := ⟨e.val.2.2, next_mem_controls (mem_edges.mp e.property).1
    (mem_edges.mp e.property).2⟩
  label e := e.val.2.1.getD nop

theorem runs_toFiniteControl (action : A → Rel S) (nop : A) (hnop : ∀ x y, action nop x y ↔ x = y)
    (p : Code A) (x y : S) :
    (toFiniteControl nop p).Runs action x y ↔ Eval action p x y := by
  let m := toFiniteControl nop p
  have hm (l : Option A) (a b : S) : action (l.getD nop) a b ↔ (l.elim Eq action) a b := by
    cases l
    · exact hnop _ _
    · rfl
  have step_iff (s t : m.State × S) :
      m.Step action s t ↔ SmallStep action (s.1.val, s.2) (t.1.val, t.2) := by
    constructor
    · rintro ⟨⟨⟨q, l, r⟩, he⟩, hq, hr, h⟩
      have hq' : q = s.1.val := congrArg Subtype.val hq
      have hr' : r = t.1.val := congrArg Subtype.val hr
      exact ⟨l, hq' ▸ hr' ▸ (mem_edges.mp he).2, (hm _ _ _).mp h⟩
    · rintro ⟨l, hl, h⟩
      refine ⟨⟨(s.1.val, l, t.1.val), mem_edges.mpr ⟨s.1.property, hl⟩⟩, ?_, ?_,
        (hm _ _ _).mpr h⟩ <;> apply Subtype.ext <;> rfl
  constructor
  · rintro ⟨q, hq, h⟩
    have hend : q.val = [] := List.isEmpty_iff.mp hq
    have hsmall := h.lift (fun z : m.State × S => (z.1.val, z.2))
      (fun _ _ h => (step_iff _ _).mp h)
    have ht : EvalList action q.val y y := by rw [hend]; rfl
    have he : EvalList action [p] x y :=
      hsmall.head_induction_on (motive := fun s _ => EvalList action s.1 s.2 y) ht
        (fun h _ ih => evalList_of_smallStep h ih)
    obtain ⟨z, hz, he⟩ := he
    exact (show z = y from he) ▸ hz
  · intro h
    have hl : ReflTransGen (SmallStep action) ([p], x) ([], y) := reaches_of_eval p [] h
    have liftPath (s : List (Code A) × S)
        (hs : ReflTransGen (SmallStep action) ([p], x) s) :
        ∃ (hs' : s.1 ∈ controls p), ReflTransGen (m.Step action) (m.start, x) (⟨s.1, hs'⟩, s.2) := by
      induction hs with
      | refl => exact ⟨m.start.property, .refl⟩
      | @tail u v _ huv ih =>
        obtain ⟨hu, hp⟩ := ih
        obtain ⟨l, hl, hstep⟩ := huv
        have hv := next_mem_controls hu hl
        exact ⟨hv, hp.tail ((step_iff _ _).mpr ⟨l, hl, hstep⟩)⟩
    obtain ⟨hmem, hp⟩ := liftPath _ hl
    exact ⟨⟨[], hmem⟩, rfl, hp⟩

end Program
end NilpotentRegister
