import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Computability.Language
import Mathlib.Data.Fintype.Vector
import Mathlib.Data.Vector.Basic
import Mathlib.Tactic

/-! Nonnegative weights on finite words and sequences of blocks. -/

namespace CesaroCFL

open scoped ENNReal

variable {α β : Type*}

open Classical

noncomputable def weight (q : α → ℝ≥0∞) (w : List α) : ℝ≥0∞ := (w.map q).prod

@[simp] lemma weight_nil (q : α → ℝ≥0∞) : weight q [] = 1 := rfl
@[simp] lemma weight_cons (q : α → ℝ≥0∞) (a : α) (w : List α) :
    weight q (a :: w) = q a * weight q w := rfl

@[simp] lemma weight_append (q : α → ℝ≥0∞) (v w : List α) :
    weight q (v ++ w) = weight q v * weight q w := by
  simp [weight]

@[simp] lemma weight_reverse (q : α → ℝ≥0∞) (w : List α) :
    weight q w.reverse = weight q w := by
  simp [weight]

@[simp] lemma weight_map (f : α → β) (q : β → ℝ≥0∞) (w : List α) :
    weight q (w.map f) = weight (q ∘ f) w := by
  simp [weight, List.map_map]

@[simp] lemma weight_const (q : ℝ≥0∞) (w : List α) :
    weight (fun _ => q) w = q ^ w.length := by
  induction w <;> simp_all [pow_succ']

@[simp] lemma weight_replicate (q : α → ℝ≥0∞) (n : ℕ) (a : α) :
    weight q (List.replicate n a) = q a ^ n := by simp [weight]

noncomputable def mass (q : α → ℝ≥0∞) (L : Set (List α)) : ℝ≥0∞ :=
  ∑' w : L, weight q w.val

lemma tsum_prod_mul (f : α → ℝ≥0∞) (g : β → ℝ≥0∞) :
    (∑' p : α × β, f p.1 * g p.2) = (∑' a, f a) * (∑' b, g b) := by
  rw [ENNReal.tsum_prod', ← ENNReal.tsum_mul_right]
  simp only [ENNReal.tsum_mul_left]

lemma tsum_list_cons (f : List α → ℝ≥0∞) :
    (∑' w, f w) = f [] + ∑' (a : α) (w : List α), f (a :: w) := by
  let e : Unit ⊕ (α × List α) ≃ List α :=
    ⟨Sum.elim (fun _ => []) (fun p => p.1 :: p.2),
      (fun w => match w with | [] => .inl () | a :: t => .inr (a, t)),
      by rintro (⟨⟩ | ⟨a, t⟩) <;> rfl, by rintro (_ | _) <;> rfl⟩
  rw [← e.tsum_eq f]
  change (∑' p : Unit ⊕ (α × List α), (fun p => f (e p)) p) = _
  rw [Summable.tsum_sum (f := fun p => f (e p)) ENNReal.summable ENNReal.summable]
  change (∑' _ : Unit, f []) + (∑' p : α × List α, f (p.1 :: p.2)) = _
  rw [ENNReal.tsum_prod', tsum_eq_single () (fun b hb => (hb (Subsingleton.elim b ())).elim)]

def _root_.List.equivSigmaVector : List α ≃ (Σ n, List.Vector α n) where
  toFun w := ⟨w.length, ⟨w, rfl⟩⟩
  invFun p := p.2.val
  left_inv _ := rfl
  right_inv := by rintro ⟨_, ⟨_, rfl⟩⟩; rfl

lemma tsum_list_weight_length (q : α → ℝ≥0∞) (f : ℕ → ℝ≥0∞) :
    (∑' w : List α, weight q w * f w.length) =
    ∑' n, (∑' a, q a) ^ n * f n := by
  have aux (n : ℕ) : (∑' w : List.Vector α n, weight q w.val) = (∑' a, q a) ^ n := by
    induction n with
    | zero =>
      let : Unique (List.Vector α 0) :=
        ⟨⟨List.Vector.nil⟩, fun w => Subtype.ext w.toList_empty⟩
      rw [tsum_eq_single (default : List.Vector α 0)
        (fun b hb => (hb (Subsingleton.elim b default)).elim), pow_zero]
      exact weight_nil q
    | succ n ih =>
      let e : α × List.Vector α n ≃ List.Vector α (n+1) :=
        ⟨fun p => List.Vector.cons p.1 p.2, fun w => (w.head, w.tail),
          by rintro ⟨a, w⟩; simp, by intro w; simp⟩
      rw [← e.tsum_eq (fun w : List.Vector α (n+1) => weight q w.val), pow_succ', ← ih]
      exact tsum_prod_mul q (fun w : List.Vector α n => weight q w.val)
  rw [← List.equivSigmaVector.symm.tsum_eq, ENNReal.tsum_sigma']
  congr 1
  funext n
  simp [List.equivSigmaVector, ENNReal.tsum_mul_right, aux]

lemma tsum_list_weight (q : α → ℝ≥0∞) :
    (∑' w : List α, weight q w) = (1 - ∑' a, q a)⁻¹ := by
  simpa [ENNReal.tsum_geometric] using tsum_list_weight_length q (fun _ => 1)

lemma mass_eq_tsum_ite (q : α → ℝ≥0∞) (L : Set (List α)) :
    mass q L = ∑' w, weight q w * (if w ∈ L then 1 else 0) := by
  rw [mass, tsum_subtype]
  apply tsum_congr
  intro w
  by_cases h : w ∈ L <;> simp [Set.indicator, h]

lemma tsum_sum_type (f : α ⊕ β → ℝ≥0∞) :
    (∑' w, f w) = (∑' a : α, f (.inl a)) + ∑' b : β, f (.inr b) :=
  Summable.tsum_sum ENNReal.summable ENNReal.summable

lemma tsum_partition (p : α → Prop) (f : α → ℝ≥0∞) :
    (∑' a, f a) =
      (∑' a : {a // p a}, f a.val) + ∑' a : {a // ¬p a}, f a.val := by
  rw [← (Equiv.sumCompl p).tsum_eq f, tsum_sum_type]
  rfl

lemma tsum_preimage_list (q : α → ℝ≥0∞) (g : α → β) (v : List β) :
    (∑' w : {w : List α // w.map g = v}, weight q w.val) =
    weight (fun b => ∑' a : {a // g a = b}, q a.val) v := by
  induction v with
  | nil =>
    let d : {w : List α // w.map g = []} := ⟨[], rfl⟩
    rw [tsum_eq_single d, weight_nil]
    · rfl
    · intro b hb
      exact (hb (Subtype.ext (List.map_eq_nil_iff.mp b.property))).elim
  | cons b v ih =>
    let e : {a // g a = b} × {w : List α // w.map g = v} ≃
        {w : List α // w.map g = b :: v} := by
      apply Equiv.ofBijective (fun p => ⟨p.1.val :: p.2.val,
        by rw [List.map_cons, p.1.property, p.2.property]⟩)
      constructor
      · rintro ⟨a, w⟩ ⟨a', w'⟩ h
        obtain ⟨ha, hw⟩ := List.cons.inj (congrArg Subtype.val h)
        exact Prod.ext (Subtype.ext ha) (Subtype.ext hw)
      · rintro ⟨_ | ⟨a, w⟩, h⟩
        · cases h
        · have h' := List.cons.inj h
          exact ⟨(⟨a, h'.1⟩, ⟨w, h'.2⟩), rfl⟩
    rw [← e.tsum_eq (fun w => weight q w.val), weight_cons, ← ih]
    exact tsum_prod_mul (fun a : {a // g a = b} => q a.val)
      (fun w : {w : List α // w.map g = v} => weight q w.val)

lemma tsum_map_weight (q : α → ℝ≥0∞) (g : α → β) (f : List β → ℝ≥0∞) :
    (∑' w : List α, weight q w * f (w.map g)) =
    ∑' v : List β, weight (fun b => ∑' a : {a // g a = b}, q a.val) v * f v := by
  rw [← ENNReal.tsum_fiberwise (fun w : List α => weight q w * f (w.map g)) (List.map g)]
  apply tsum_congr
  intro v
  calc
    _ = ∑' w : {w : List α // w.map g = v}, weight q w.val * f v :=
      tsum_congr (fun w => by rw [w.property])
    _ = _ := by rw [ENNReal.tsum_mul_right, tsum_preimage_list]

lemma tsum_fiber_fst (q : α × β → ℝ≥0∞) (a : α) :
    (∑' p : {p : α × β // p.1 = a}, q p.val) = ∑' b, q (a, b) := by
  let e : β ≃ {p : α × β // p.1 = a} :=
    ⟨fun b => ⟨(a, b), rfl⟩, fun p => p.val.2, fun _ => rfl,
      fun p => Subtype.ext (Prod.ext p.property.symm rfl)⟩
  exact (e.tsum_eq (fun p => q p.val)).symm

lemma tsum_fiber_snd (q : α × β → ℝ≥0∞) (b : β) :
    (∑' p : {p : α × β // p.2 = b}, q p.val) = ∑' a, q (a, b) := by
  let e : α ≃ {p : α × β // p.2 = b} :=
    ⟨fun a => ⟨(a, b), rfl⟩, fun p => p.val.1, fun _ => rfl,
      fun p => Subtype.ext (Prod.ext rfl p.property.symm)⟩
  exact (e.tsum_eq (fun p => q p.val)).symm

/-- The finite solution of a renewal equation. -/
lemma solve_renewal {x a b : ℝ≥0∞} (hx : x ≠ ∞) (hb : b < 1)
    (h : x = a + b * x) : x = a / (1 - b) := by
  have hal : a ≤ x := (show a ≤ a + b * x from le_self_add).trans_eq h.symm
  have ha : a ≠ ∞ := ne_top_of_le_ne_top hx hal
  have hb' : b ≠ ∞ := ne_top_of_lt (hb.trans ENNReal.one_lt_top)
  have h₁ : b.toReal < 1 := by
    simpa using (ENNReal.toReal_lt_toReal hb' ENNReal.one_ne_top).mpr hb
  have h₂ : x.toReal = a.toReal + b.toReal * x.toReal := by
    simpa [ENNReal.toReal_add ha (ENNReal.mul_ne_top hb' hx), ENNReal.toReal_mul]
      using congrArg ENNReal.toReal h
  apply (ENNReal.toReal_eq_toReal_iff' hx
    (ENNReal.div_ne_top ha (tsub_pos_of_lt hb).ne')).mp
  rw [ENNReal.toReal_div, ENNReal.toReal_sub_of_le hb.le ENNReal.one_ne_top,
    ENNReal.toReal_one, eq_div_iff (by linarith : 1 - b.toReal ≠ 0)]
  linarith only [h₂, (show x.toReal * (1 - b.toReal) =
    x.toReal - b.toReal * x.toReal by ring)]

end CesaroCFL
