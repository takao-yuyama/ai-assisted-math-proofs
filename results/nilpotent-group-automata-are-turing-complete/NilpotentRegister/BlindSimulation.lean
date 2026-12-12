import NilpotentRegister.Register
import NilpotentRegister.TwoCounters

/-! Two E registers simulate two counters without consulting the group register in any transition. -/

namespace NilpotentRegister
namespace BlindSimulation

open Program Relation
open RegularExpression (char)

abbrev Registers := E × E

def RightMul [Group G] (a : G) : Rel G := fun g h => h = g * a

def Action [Group G] : (Option Alphabet × G) → Rel (List Alphabet × G) :=
  Labeled RightMul

def weight : TwoCounters.Op → Registers
  | .add a b => (E.shift a, E.shift b)
  | .testFst => (E.U, 1)
  | .testSnd => (1, E.U)

def balance (g : Registers) : TwoCounters.Store :=
  ((g.1 : Register).x, (g.2 : Register).x)

private def middle (g : Registers) : ℤ × ℤ :=
  ((g.1 : Register).q, (g.2 : Register).q)

def squares (g : Registers) : ℤ × ℤ :=
  ((g.1 : Register).r, (g.2 : Register).r)

private def BlindStep : (Option Alphabet × TwoCounters.Op) → Rel (List Alphabet × Registers) :=
  fun (a, op) => Action (a, weight op)

private def project (s : List Alphabet × Registers) : List Alphabet × TwoCounters.Store :=
  (s.1, balance s.2)

@[simp] theorem balance_one : balance 1 = (0, 0) := rfl

theorem weight_increases_squares (op : TwoCounters.Op) (g : Registers) :
    squares g ≤ squares (g * weight op) := by
  cases op
  · simp [weight, squares, Register.shift]
  · simp [weight, squares, Register.U, Register.mark, Prod.le_def, sq_nonneg]
  · simp [weight, squares, Register.U, Register.mark, Prod.le_def, sq_nonneg]

private theorem balance_step (op : TwoCounters.Op) (g : Registers)
    (h : squares g = squares (g * weight op)) :
    TwoCounters.Step op (balance g) (balance (g * weight op)) := by
  cases op with
  | add a b => simp [TwoCounters.Step, balance, weight, Register.shift]
  | testFst =>
    have hz : (g.1 : Register).x = 0 := by
      simpa [squares, weight, Register.U, Register.mark] using congrArg Prod.fst h
    simp [TwoCounters.Step, balance, weight, Register.U, Register.mark, hz]
  | testSnd =>
    have hz : (g.2 : Register).x = 0 := by
      simpa [squares, weight, Register.U, Register.mark] using congrArg Prod.snd h
    simp [TwoCounters.Step, balance, weight, Register.U, Register.mark, hz]

private theorem eval_sound (p : Code (Option Alphabet × TwoCounters.Op))
    {s t : List Alphabet × Registers} (h : Eval BlindStep p s t)
    (hr : squares s.2 = squares t.2) :
    Eval (Labeled TwoCounters.Step) p (project s) (project t) := by
  have hh := eval_of_preserves (fun s => squares s.2) project
    (a := BlindStep) (b := Labeled TwoCounters.Step)
    (fun (a, op) {_ _} ⟨_, hm⟩ => by
      change _ = _ at hm
      rw [hm]
      exact weight_increases_squares op _)
    (fun (a, op) {_ _} ⟨hr, hm⟩ he => by
      refine ⟨hr, ?_⟩
      change _ = _ at hm
      rw [hm] at he ⊢
      exact balance_step op _ he)
    p h
  exact hh.2 hr

private def Agrees (base : Registers) (s : List Alphabet × TwoCounters.Store)
    (t : List Alphabet × Registers) : Prop :=
  project t = s ∧ middle t.2 = middle base ∧ squares t.2 = squares base

private theorem eval_complete (p : Code (Option Alphabet × TwoCounters.Op))
    (s : List Alphabet × Registers) (t : List Alphabet × TwoCounters.Store)
    (h : Eval (Labeled TwoCounters.Step) p (project s) t) :
    ∃ t', Eval BlindStep p s t' ∧ Agrees s.2 t t' := by
  refine eval_lift (R := Agrees s.2) (fun (a, op) u g v hR hs => ?_) p
    ⟨rfl, rfl, rfl⟩ h
  rcases hR with ⟨hR, hq, hr⟩
  subst u
  refine ⟨(v.1, g.2 * weight op), ⟨hs.1, rfl⟩, ?_, ?_, ?_⟩
  · apply Prod.ext
    · rfl
    have hv := hs.2
    cases op <;> simp_all [project, balance, weight, TwoCounters.Step, Register.U,
      Register.mark, Register.shift]
  · rw [← hq]
    have hv := hs.2
    cases op <;> simp_all [project, weight, middle, balance, TwoCounters.Step, Register.U,
      Register.mark, Register.shift]
  · rw [← hr]
    have hv := hs.2
    cases op <;> simp_all [project, weight, squares, balance, TwoCounters.Step, Register.U,
      Register.mark, Register.shift]

def powers [Group G] (a : G) : Code G :=
  (char a + char a⁻¹).star

theorem eval_powers [Group G] (a g h : G) :
    Eval RightMul (powers a) g h ↔ ∃ n : ℤ, h = g * a ^ n := by
  change ReflTransGen (fun x y => y = x * a ∨ y = x * a⁻¹) g h ↔ _
  constructor
  · intro hpath
    induction hpath with
    | refl => exact ⟨0, by simp⟩
    | tail _ hm ih =>
      obtain ⟨n, rfl⟩ := ih
      rcases hm with rfl | rfl
      · exact ⟨n + 1, by rw [zpow_add_one, mul_assoc]⟩
      · exact ⟨n - 1, by rw [zpow_sub_one, mul_assoc]⟩
  · rintro ⟨n, rfl⟩
    induction n using Int.induction_on with
    | zero => simpa using
        (ReflTransGen.refl (r := fun x y => y = x * a ∨ y = x * a⁻¹) (a := g))
    | succ n ih =>
      rw [zpow_add_one, ← mul_assoc]
      exact ih.tail (Or.inl rfl)
    | pred n ih =>
      rw [zpow_sub_one, ← mul_assoc]
      exact ih.tail (Or.inr rfl)

def clean : Code (Option Alphabet × Registers) :=
  silent (powers (E.U, 1) * powers (1, E.U))

theorem eval_clean (g : Registers) (w : List Alphabet) :
    Eval Action clean (w, g) ([], 1) ↔
      w = [] ∧ ∃ a b : ℤ, g = (E.mark a, E.mark b) := by
  simp only [clean, Action, eval_silent, eval_mul, eval_powers]
  rw [eq_comm (a := ([] : List Alphabet))]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨u, ⟨a, rfl⟩, b, he⟩
    have h₁ : g.1 * E.U ^ a = 1 := by simpa using (congrArg Prod.fst he).symm
    have h₂ : g.2 * E.U ^ b = 1 := by simpa using (congrArg Prod.snd he).symm
    refine ⟨-a, -b, Prod.ext ?_ ?_⟩
    · exact (eq_inv_of_mul_eq_one_left h₁).trans (zpow_neg E.U a).symm
    · exact (eq_inv_of_mul_eq_one_left h₂).trans (zpow_neg E.U b).symm
  · rintro ⟨a, b, rfl⟩
    refine ⟨_, ⟨-a, rfl⟩, -b, Prod.ext ?_ ?_⟩
    · simp [E.mark]
    · simp [E.mark]

/-- Compile translations and tests to blind group operations and clean up the test counts. -/
def compile (p : Code (Option Alphabet × TwoCounters.Op)) : Code (Option Alphabet × Registers) :=
  p.map (fun (a, op) => (a, weight op)) * clean

theorem eval_compile (p : Code (Option Alphabet × TwoCounters.Op)) (w : List Alphabet) :
    Eval Action (compile p) (w, 1) ([], 1) ↔
      Eval (Labeled TwoCounters.Step) p (w, (0, 0)) ([], (0, 0)) := by
  have hmap (u v : List Alphabet × Registers) :
      Eval Action (p.map (fun (a, op) => (a, weight op))) u v ↔ Eval BlindStep p u v :=
    eval_map _ _ _ _ _
  simp only [compile, eval_mul, hmap]
  constructor
  · rintro ⟨⟨v, g⟩, hrun, hclean⟩
    obtain ⟨rfl, a, b, rfl⟩ := (eval_clean _ _).mp hclean
    have h := eval_sound p hrun (by simp [squares, Register.mark])
    simpa [project, balance, Register.mark] using h
  · intro h
    obtain ⟨⟨v, g⟩, hrun, hbal, hmid, hsq⟩ :=
      eval_complete p (w, 1) ([], (0, 0)) (by simpa [project] using h)
    have hv : v = [] := congrArg Prod.fst hbal
    have hx₁ : (g.1 : Register).x = 0 := congrArg (fun s => s.2.1) hbal
    have hx₂ : (g.2 : Register).x = 0 := congrArg (fun s => s.2.2) hbal
    have hq₁ : (g.1 : Register).q = 0 := congrArg Prod.fst hmid
    have hq₂ : (g.2 : Register).q = 0 := congrArg Prod.snd hmid
    have hr₁ : (g.1 : Register).r = 0 := congrArg Prod.fst hsq
    have hr₂ : (g.2 : Register).r = 0 := congrArg Prod.snd hsq
    refine ⟨(v, g), hrun, (eval_clean _ _).mpr ⟨hv, (g.1 : Register).p, (g.2 : Register).p, ?_⟩⟩
    apply Prod.ext <;> apply Subtype.ext
    · rw [E.coe_mark]
      exact Register.ext hx₁ rfl hq₁ hr₁
    · rw [E.coe_mark]
      exact Register.ext hx₂ rfl hq₂ hr₂

end BlindSimulation
end NilpotentRegister
