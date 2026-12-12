import Mathlib.Computability.RegularExpressions
import Mathlib.Logic.Relation

/-! Relational execution of finite programs built from regular expressions. -/

namespace NilpotentRegister
namespace Program

open Relation

abbrev Rel (S : Type*) := S → S → Prop
abbrev Code := RegularExpression

/-- Relational semantics of choice, sequencing, and finite repetition. -/
def Eval (action : A → Rel S) : Code A → Rel S
  | .zero => fun _ _ => False
  | .epsilon => Eq
  | .char a => action a
  | .plus p q => fun s t => Eval action p s t ∨ Eval action q s t
  | .comp p q => Relation.Comp (Eval action p) (Eval action q)
  | .star p => ReflTransGen (Eval action p)

@[simp] theorem eval_zero (action : A → Rel S) (s t : S) :
    Eval action (0 : Code A) s t ↔ False := Iff.rfl

@[simp] theorem eval_one (action : A → Rel S) (s t : S) :
    Eval action (1 : Code A) s t ↔ s = t := Iff.rfl

@[simp] theorem eval_char (action : A → Rel S) (a : A) (s t : S) :
    Eval action (.char a) s t ↔ action a s t := Iff.rfl

@[simp] theorem eval_add (action : A → Rel S) (p q : Code A) (s t : S) :
    Eval action (p + q) s t ↔ Eval action p s t ∨ Eval action q s t := Iff.rfl

@[simp] theorem eval_mul (action : A → Rel S) (p q : Code A) (s t : S) :
    Eval action (p * q) s t ↔ ∃ u, Eval action p s u ∧ Eval action q u t := Iff.rfl

@[simp] theorem eval_star (action : A → Rel S) (p : Code A) (s t : S) :
    Eval action p.star s t ↔ ReflTransGen (Eval action p) s t := Iff.rfl

/-- A finite choice of programs. -/
def choose (p : B → Code A) (xs : List B) : Code A :=
  xs.foldr (fun b q => p b + q) 0

@[simp] theorem eval_choose (action : A → Rel S) (p : B → Code A) (xs : List B) :
    Eval action (choose p xs) s t ↔ ∃ b ∈ xs, Eval action (p b) s t := by
  induction xs with
  | nil => simp [choose]
  | cons b bs ih =>
    change Eval action (p b + choose p bs) s t ↔ _
    simp only [eval_add, ih, List.mem_cons, or_and_right, exists_or, exists_eq_left]

/-- Execution in a different model, with exactly the same exits from represented states. -/
def Simulates (encode : S → T) (r : Rel S) (s : Rel T) : Prop :=
  ∀ x y, s (encode x) y ↔ ∃ z, r x z ∧ encode z = y

namespace Simulates

theorem refl (e : S → T) : Simulates e Eq Eq := by
  intro x y
  simp

theorem comp {e : S → T} {r r' : Rel S} {s s' : Rel T}
    (h : Simulates e r s) (h' : Simulates e r' s') :
    Simulates e (Relation.Comp r r') (Relation.Comp s s') := by
  intro x y
  constructor
  · rintro ⟨u, hu, hv⟩
    obtain ⟨v, hv', rfl⟩ := (h x u).mp hu
    obtain ⟨w, hw, rfl⟩ := (h' v y).mp hv
    exact ⟨w, ⟨v, hv', hw⟩, rfl⟩
  · rintro ⟨z, ⟨v, hv, hz⟩, rfl⟩
    exact ⟨e v, (h _ _).mpr ⟨v, hv, rfl⟩, (h' _ _).mpr ⟨z, hz, rfl⟩⟩

theorem star {e : S → T} {r : Rel S} {s : Rel T} (h : Simulates e r s) :
    Simulates e (ReflTransGen r) (ReflTransGen s) := by
  intro x y
  constructor
  · intro hy
    induction hy with
    | refl => exact ⟨x, .refl, rfl⟩
    | tail _ hz ih =>
      obtain ⟨u, hu, rfl⟩ := ih
      obtain ⟨v, hv, rfl⟩ := (h _ _).mp hz
      exact ⟨v, hu.tail hv, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    induction hz with
    | refl => exact .refl
    | tail _ hy ih => exact ih.tail ((h _ _).mpr ⟨_, hy, rfl⟩)

end Simulates

/-- Replace each instruction by a finite program in another instruction set. -/
def subst (compile : A → Code B) : Code A → Code B
  | .zero => 0
  | .epsilon => 1
  | .char a => compile a
  | .plus p q => subst compile p + subst compile q
  | .comp p q => subst compile p * subst compile q
  | .star p => (subst compile p).star

theorem eval_subst {a : A → Rel S} {b : B → Rel T} {e : S → T}
    {compile : A → Code B} (h : ∀ x, Simulates e (a x) (Eval b (compile x)))
    (p : Code A) : Simulates e (Eval a p) (Eval b (subst compile p)) := by
  induction p with
  | zero => intro x y; simp [Eval, subst]
  | epsilon => exact Simulates.refl e
  | char x => exact h x
  | plus p q hp hq =>
    intro x y
    simp only [Eval, subst, eval_add, hp x y, hq x y, ← exists_or, or_and_right]
  | comp p q hp hq => exact hp.comp hq
  | star p hp => exact hp.star

theorem eval_map (f : A → B) (a : B → Rel S) (p : Code A) (x y : S) :
    Eval a (p.map f) x y ↔ Eval (fun b => a (f b)) p x y := by
  have hm : subst (fun b => RegularExpression.char (f b)) p = p.map f := by
    induction p <;> simp_all [subst, RegularExpression.map]
  have h (b : A) : Simulates id (fun x y => a (f b) x y)
      (Eval a (.char (f b))) := by intro s t; simp
  simpa [hm] using eval_subst h p x y

/-- Lift a run across a relation by lifting each possible step. -/
theorem eval_lift {a : A → Rel S} {b : A → Rel T} {R : S → T → Prop}
    (liftStep : ∀ op ⦃s t s'⦄, R s t → a op s s' → ∃ t', b op t t' ∧ R s' t')
    (p : Code A) {s s' : S} {t : T} (h : R s t) (hr : Eval a p s s') :
    ∃ t', Eval b p t t' ∧ R s' t' := by
  induction p generalizing s s' t with
  | zero => exact False.elim hr
  | epsilon => obtain rfl : s = s' := hr; exact ⟨t, rfl, h⟩
  | char op => exact liftStep op h hr
  | plus p q hp hq =>
    rcases hr with hr | hr
    · obtain ⟨t', ht', hR⟩ := hp h hr
      exact ⟨t', Or.inl ht', hR⟩
    · obtain ⟨t', ht', hR⟩ := hq h hr
      exact ⟨t', Or.inr ht', hR⟩
  | comp p q hp hq =>
    obtain ⟨u, hu, hv⟩ := hr
    obtain ⟨v, hv', hR⟩ := hp h hu
    obtain ⟨t', ht', hR'⟩ := hq hR hv
    exact ⟨t', ⟨v, hv', ht'⟩, hR'⟩
  | star p hp =>
    change ReflTransGen (Eval a p) s s' at hr
    induction hr with
    | refl => exact ⟨t, ReflTransGen.refl, h⟩
    | tail _ hu ih =>
      obtain ⟨v, hv, hR⟩ := ih
      obtain ⟨w, hw, hR'⟩ := hp hR hu
      exact ⟨w, (show ReflTransGen (Eval b p) t v from hv).tail hw, hR'⟩

/-- If a quantity is nondecreasing along every step, an execution that preserves the
quantity can only use steps that preserve it. -/
theorem eval_of_preserves {a : A → Rel S} {b : A → Rel T} {Q : Type*} [PartialOrder Q]
    (measure : S → Q) (project : S → T)
    (increase : ∀ op ⦃s t⦄, a op s t → measure s ≤ measure t)
    (preserve : ∀ op ⦃s t⦄, a op s t → measure s = measure t → b op (project s) (project t))
    (p : Code A) {s t : S} (h : Eval a p s t) :
    measure s ≤ measure t ∧ (measure s = measure t → Eval b p (project s) (project t)) := by
  induction p generalizing s t with
  | zero => exact False.elim h
  | epsilon => obtain rfl : s = t := h; exact ⟨le_rfl, fun _ => rfl⟩
  | char op => exact ⟨increase op h, preserve op h⟩
  | plus p q hp hq =>
    rcases h with h | h
    · exact ⟨(hp h).1, fun he => Or.inl ((hp h).2 he)⟩
    · exact ⟨(hq h).1, fun he => Or.inr ((hq h).2 he)⟩
  | comp p q hp hq =>
    obtain ⟨u, hu, hv⟩ := h
    obtain ⟨h₁, hp⟩ := hp hu
    obtain ⟨h₂, hq⟩ := hq hv
    refine ⟨h₁.trans h₂, fun he => ?_⟩
    have hm := le_antisymm h₁ (h₂.trans (le_of_eq he.symm))
    exact ⟨project u, hp hm, hq (hm.symm.trans he)⟩
  | star p hp =>
    change ReflTransGen (Eval a p) s t at h
    induction h with
    | refl => exact ⟨le_rfl, fun _ => ReflTransGen.refl⟩
    | tail _ hv ih =>
      obtain ⟨h₁, hu⟩ := ih
      obtain ⟨h₂, hv⟩ := hp hv
      refine ⟨h₁.trans h₂, fun he => ?_⟩
      have hm := le_antisymm h₁ (h₂.trans (le_of_eq he.symm))
      exact (show ReflTransGen (Eval b p) _ _ from hu hm).tail (hv (hm.symm.trans he))

/-- A labeled action takes its input from the front of the remaining word. -/
def Labeled (a : A → Rel S) : (Option Alphabet × A) → Rel (List Alphabet × S) :=
  fun (label, op) (u, s) (v, t) => label.toList ++ v = u ∧ a op s t

/-- Execute a program without reading any input. -/
def silent (p : Code A) : Code (Option Alphabet × A) := p.map (none, ·)

theorem eval_silent (a : A → Rel S) (p : Code A) (w : List Alphabet) (s : S)
    (x : List Alphabet × S) :
    Eval (Labeled a) (silent p) (w, s) x ↔ x.1 = w ∧ Eval a p s x.2 := by
  have h (op : A) :
      Simulates (fun t => (w, t)) (a op) (Eval (Labeled a) (.char (none, op))) := by
    rintro t ⟨v, u⟩
    simp [Labeled, eq_comm (a := w), and_comm]
  have hm : subst (fun op => .char ((none : Option Alphabet), op)) p = silent p := by
    induction p <;> simp_all [subst, silent, RegularExpression.map]
  simpa [hm, Prod.ext_iff, and_assoc, and_left_comm, and_comm, eq_comm (a := w)] using
    eval_subst h p s x

theorem Simulates.with_input {a : A → Rel S} {b : B → Rel T} {e : S → T}
    {nop : B} (hnop : ∀ x y, b nop x y ↔ x = y)
    {op : A} {macroCode : Code B} (h : Simulates e (a op) (Eval b macroCode))
    (label : Option Alphabet) :
    Simulates (fun x : List Alphabet × S => (x.1, e x.2)) (Labeled a (label, op))
      (Eval (Labeled b) (RegularExpression.char (label, nop) * silent macroCode)) := by
  rintro ⟨u, x⟩ ⟨v, y⟩
  change (∃ m : List Alphabet × T, (label.toList ++ m.1 = u ∧ b nop (e x) m.2) ∧
    Eval (Labeled b) (silent macroCode) m (v, y)) ↔
      ∃ z : List Alphabet × S, (label.toList ++ z.1 = u ∧ a op x z.2) ∧
        (z.1, e z.2) = (v, y)
  constructor
  · rintro ⟨⟨w, t⟩, ⟨hr, ht⟩, hv⟩
    obtain rfl := (hnop _ _).mp ht
    obtain ⟨rfl, he⟩ := (eval_silent b macroCode w (e x) (v, y)).mp hv
    obtain ⟨z, hz, rfl⟩ := (h _ _).mp he
    exact ⟨(v, z), ⟨hr, hz⟩, rfl⟩
  · rintro ⟨⟨w, z⟩, ⟨hr, hz⟩, hw⟩
    cases hw
    exact ⟨(w, e x), ⟨hr, (hnop _ _).mpr rfl⟩,
      (eval_silent b macroCode w (e x) _).mpr ⟨rfl, (h _ _).mpr ⟨z, hz, rfl⟩⟩⟩

end Program
end NilpotentRegister
