import NilpotentRegister.EffectiveWordProblem
import Mathlib.LinearAlgebra.Matrix.Block

/-! Integer unitriangular matrices and effective evaluation of products. -/

namespace NilpotentRegister

open Matrix

private theorem diag_mul_of_isUpperTriangular {n : ℕ} {a b : Matrix (Fin n) (Fin n) ℤ}
    (ha : a.IsUpperTriangular) (hb : b.IsUpperTriangular) (i : Fin n) :
    (a * b) i i = a i i * b i i := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · intro k _ hk
    rcases lt_or_gt_of_ne hk with h | h
    · rw [ha h, zero_mul]
    · rw [hb h, mul_zero]
  · simp

/-- The group of upper unitriangular integer matrices. -/
def unitriangular (n : ℕ) : Subgroup (Matrix (Fin n) (Fin n) ℤ)ˣ where
  carrier := {A | (A : Matrix (Fin n) (Fin n) ℤ).IsUpperTriangular ∧
    ∀ i, (A : Matrix (Fin n) (Fin n) ℤ) i i = 1}
  one_mem' := ⟨Matrix.blockTriangular_one, by simp⟩
  mul_mem' {a b} ha hb :=
    ⟨ha.1.mul hb.1, fun i => by
      change ((a : Matrix (Fin n) (Fin n) ℤ) * b) i i = 1
      rw [diag_mul_of_isUpperTriangular ha.1 hb.1, ha.2, hb.2, mul_one]⟩
  inv_mem' {a} ha := by
    have h : (↑a⁻¹ : Matrix (Fin n) (Fin n) ℤ).IsUpperTriangular := by
      rw [← Matrix.inv_eq_right_inv a.mul_inv]
      exact Matrix.blockTriangular_inv_of_blockTriangular ha.1
    refine ⟨h, fun i => ?_⟩
    have he := diag_mul_of_isUpperTriangular ha.1 h i
    rw [a.mul_inv, Matrix.one_apply_eq, ha.2, one_mul] at he
    exact he.symm

namespace IntegerMatrices

open Primrec EffectiveRuns

private abbrev Encoded (n : ℕ) := Fin n → Fin n → Difference

private def ofMatrix {n : ℕ} (a : Matrix (Fin n) (Fin n) ℤ) : Encoded n := fun i j => ofInt (a i j)

private def toMatrix {n : ℕ} (a : Encoded n) : Matrix (Fin n) (Fin n) ℤ := fun i j => value (a i j)

private theorem toMatrix_ofMatrix {n : ℕ} (a : Matrix (Fin n) (Fin n) ℤ) :
    toMatrix (ofMatrix a) = a := by ext i j; exact value_ofInt _

private def product {n : ℕ} (a b : Encoded n) : Encoded n :=
  fun i j => ∑ k, EffectiveRuns.mul (a i k) (b k j)

private theorem toMatrix_product {n : ℕ} (a b : Encoded n) :
    toMatrix (product a b) = toMatrix a * toMatrix b := by
  have hv : ∀ (s : Finset (Fin n)) (f : Fin n → Difference),
      value (∑ i ∈ s, f i) = ∑ i ∈ s, value (f i) := by
    intro s f
    induction s using Finset.induction_on with
    | empty => rfl
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      change value (EffectiveRuns.add _ _) = _
      rw [value_add, ih]
  ext i j
  simp only [toMatrix, product, Matrix.mul_apply, hv, value_mul]

private theorem primrec_sum {A : Type*} [Primcodable A] {n : ℕ} (f : Fin n → A → Difference)
    (hf : ∀ i, Primrec (f i)) : Primrec fun p => ∑ i, f i p := by
  induction n with
  | zero =>
    simp only [Fin.sum_univ_zero]
    exact const (0 : Difference)
  | succ n ih =>
    simp only [Fin.sum_univ_succ]
    exact primrec_add.comp (hf 0) (ih (fun i => f i.succ) (fun i => hf i.succ))

private theorem primrec_entry {n : ℕ} (i j : Fin n) : Primrec fun a : Encoded n => a i j :=
  fin_app.comp (fin_app.comp Primrec.id (const i)) (const j)

private theorem primrec_of_entries {A B : Type*} [Primcodable A] [Primcodable B]
    {n : ℕ} {f : A → Fin n → Fin n → B} (h : ∀ i j, Primrec fun a => f a i j) :
    Primrec f :=
  Primrec.fin_curry.mpr (((Primrec.fin_curry₁ (f := fun i a => f a i)).mpr fun i =>
    Primrec.fin_curry.mpr (((Primrec.fin_curry₁ (f := fun j a => f a i j)).mpr (h i)).swap)).swap)

private theorem primrec_product {n : ℕ} : Primrec₂ (@product n) := by
  change Primrec fun p : Encoded n × Encoded n => product p.1 p.2
  exact primrec_of_entries fun i j => primrec_sum _ fun k =>
      primrec_mul.comp ((primrec_entry i k).comp fst) ((primrec_entry k j).comp snd)

private def equalValue (a b : Difference) : Bool := (a.1 + b.2) == (b.1 + a.2)

private theorem equalValue_eq_true (a b : Difference) : equalValue a b = true ↔ value a = value b := by
  simp only [equalValue, value, beq_iff_eq]
  omega

private theorem primrec_equalValue : Primrec₂ equalValue :=
  (Primrec.beq.comp (nat_add.comp (fst.comp fst) (snd.comp snd))
    (nat_add.comp (fst.comp snd) (snd.comp fst))).to₂

private def idCheck {n : ℕ} (a : Encoded n) : Bool :=
    ((fun i j => equalValue (a i j) (ofMatrix (1 : Matrix (Fin n) (Fin n) ℤ) i j)) :
      Fin n → Fin n → Bool) == (fun _ _ => true)

private theorem primrec_idCheck {n : ℕ} : Primrec (@idCheck n) := by
  apply Primrec.beq.comp ?_ (const _)
  apply primrec_of_entries
  intro i j
  exact primrec_equalValue.comp (primrec_entry i j) (const _)

theorem hasREWordProblem_units (n : ℕ) : HasREWordProblem (Matrix (Fin n) (Fin n) ℤ)ˣ := by
  intro A _ _ f
  let encode (a : A) := ofMatrix (f a : Matrix (Fin n) (Fin n) ℤ)
  let evaluate (w : List A) :=
    w.foldr (fun a acc => product (encode a) acc) (ofMatrix 1)
  have heval : Primrec evaluate :=
    list_foldr Primrec.id (const _)
      (primrec_product.comp ((Primrec.dom_finite encode).comp (fst.comp snd)) (snd.comp snd)).to₂
  have hval (w : List A) : toMatrix (evaluate w) = (w.map f).prod.val := by
    induction w with
    | nil => exact toMatrix_ofMatrix 1
    | cons a w ih =>
      change toMatrix (product (encode a) (evaluate w)) = _
      rw [toMatrix_product, ih, toMatrix_ofMatrix]
      rfl
  exact ((primrec_idCheck.comp heval).to_comp.computablePred.to_re).of_eq fun w => by
    change (fun i j => equalValue (evaluate w i j) (ofMatrix (1 : Matrix (Fin n) (Fin n) ℤ) i j)) =
      (fun _ _ => true) ↔ (w.map f).prod = 1
    rw [← Units.val_inj, ← hval]
    change _ ↔ toMatrix (evaluate w) = (1 : Matrix (Fin n) (Fin n) ℤ)
    exact ⟨fun h => Matrix.ext fun i j => by
      have he := congrFun (congrFun h i) j
      rw [equalValue_eq_true] at he
      simpa only [toMatrix, ofMatrix, value_ofInt] using he,
      fun h => funext fun i => funext fun j => (equalValue_eq_true _ _).mpr
        ((congrFun (congrFun h i) j).trans (value_ofInt _).symm)⟩

/-- The word problem transfers along an injective group homomorphism. -/
theorem hasREWordProblem_of_injective {G H : Type} [Group G] [Group H] (f : G →* H)
    (hf : Function.Injective f) (h : HasREWordProblem H) : HasREWordProblem G := by
  intro A _ _ a
  apply (h (f ∘ a)).of_eq
  intro w
  change (w.map (f ∘ a)).prod = 1 ↔ (w.map a).prod = 1
  rw [← List.map_map, ← map_list_prod, ← map_one f, hf.eq_iff]

theorem hasREWordProblem_unitriangular (n : ℕ) : HasREWordProblem (unitriangular n) :=
  hasREWordProblem_of_injective (unitriangular n).subtype Subtype.val_injective
    (hasREWordProblem_units n)

end IntegerMatrices
end NilpotentRegister
