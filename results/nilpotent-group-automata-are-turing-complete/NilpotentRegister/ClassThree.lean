import NilpotentRegister.CyclicLowerCentralFactor

/-! Commutator identities in groups of nilpotency class at most three. -/

namespace NilpotentRegister

open Subgroup
open scoped commutatorElement

section
variable {Q : Type} [Group Q]

theorem commutator_mem_lower_succ (a : Q) {b : Q} {i : ℕ} (hb : b ∈ lower Q i) :
    ⁅a, b⁆ ∈ lower Q (i + 1) := by
  change ⁅a, b⁆ ∈ ⁅lower Q i, (⊤ : Subgroup Q)⁆
  rw [Subgroup.commutator_comm]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top a) hb

theorem lower_two_le_center (h : lower Q 3 = ⊥) : lower Q 2 ≤ Subgroup.center Q :=
  Subgroup.commutator_top_right_eq_bot_iff_le_center.mp h

def triple (a b c : Q) : Q := ⁅a, ⁅b, c⁆⁆

theorem triple_mem_lower_two (a b c : Q) : triple a b c ∈ lower Q 2 :=
  commutator_mem_lower_succ a (i := 1) (commutator_mem_lower_succ b (i := 0) (mem_top c))

private theorem conj_eq_of_commute {a b : Q} (h : Commute a b) : a * b * a⁻¹ = b := by
  rw [h.eq, mul_inv_cancel_right]

private theorem triple_mul_left (h : lower Q 3 = ⊥) (a b c d : Q) :
    triple (a * b) c d = triple a c d * triple b c d := by
  unfold triple
  have ha : Commute a ⁅b, ⁅c, d⁆⁆ :=
    Subgroup.mem_center_iff.mp (lower_two_le_center h (triple_mem_lower_two b c d)) a
  have hb : Commute ⁅b, ⁅c, d⁆⁆ ⁅a, ⁅c, d⁆⁆ :=
    Subgroup.mem_center_iff.mp (lower_two_le_center h (triple_mem_lower_two a c d)) _
  rw [commutatorElement_mul_left_eq_conj_mul, conj_eq_of_commute ha, hb.eq]

private theorem commutator_mul_right_lower_one (h : lower Q 3 = ⊥)
    (a : Q) {x y : Q} (hy : y ∈ lower Q 1) :
    ⁅a, x * y⁆ = ⁅a, x⁆ * ⁅a, y⁆ := by
  have hc : Commute x ⁅a,y⁆ :=
    Subgroup.mem_center_iff.mp (lower_two_le_center h (commutator_mem_lower_succ a hy)) x
  calc
    ⁅a, x * y⁆ = ⁅a, x⁆ * (x * ⁅a,y⁆ * x⁻¹) := by
      simp only [commutatorElement_mul_right_eq_mul_conj, mul_assoc]
    _ = _ := by rw [conj_eq_of_commute hc]

private theorem commutator_conj_right_lower_one (h : lower Q 3 = ⊥)
    (a b : Q) {x : Q} (hx : x ∈ lower Q 1) : ⁅a, b * x * b⁻¹⁆ = ⁅a, x⁆ := by
  have hcomm : Commute a ⁅b, x⁆ :=
    Subgroup.mem_center_iff.mp (lower_two_le_center h (commutator_mem_lower_succ b hx)) a
  have he : b * x * b⁻¹ = ⁅b, x⁆ * x := conj_eq_commutatorElement_mul
  rw [he, commutatorElement_mul_right_eq_mul_conj, hcomm.commutator_eq, one_mul]
  exact conj_eq_of_commute (Subgroup.mem_center_iff.mp
    (lower_two_le_center h (commutator_mem_lower_succ a hx)) _)

private theorem triple_mul_middle (h : lower Q 3 = ⊥) (a b c d : Q) :
    triple a (b * c) d = triple a b d * triple a c d := by
  unfold triple
  have hx : ⁅c,d⁆ ∈ lower Q 1 := commutator_mem_lower_succ c (i := 0) (mem_top d)
  have hy : ⁅b,d⁆ ∈ lower Q 1 := commutator_mem_lower_succ b (i := 0) (mem_top d)
  have hb : Commute ⁅a, ⁅c, d⁆⁆ ⁅a, ⁅b, d⁆⁆ :=
    Subgroup.mem_center_iff.mp (lower_two_le_center h (triple_mem_lower_two a b d)) _
  rw [commutatorElement_mul_left_eq_conj_mul, commutator_mul_right_lower_one h a hy,
    commutator_conj_right_lower_one h a b hx, hb.eq]

private theorem triple_swap_last (h : lower Q 3 = ⊥) (a b c : Q) :
    triple a b c * triple a c b = 1 := by
  unfold triple
  have hy : ⁅c,b⁆ ∈ lower Q 1 := commutator_mem_lower_succ c (i := 0) (mem_top b)
  rw [← commutator_mul_right_lower_one h a hy, ← commutatorElement_inv b c,
    mul_inv_cancel, commutatorElement_one_right]

private theorem lower_two_eq_bot_of_triple_eq_one
    (h : ∀ a b c : Q, triple a b c = 1) : lower Q 2 = ⊥ := by
  apply le_antisymm _ bot_le
  change ⁅lower Q 1, (⊤ : Subgroup Q)⁆ ≤ ⊥
  rw [Subgroup.commutator_le]
  intro x hx y _
  have hz : lower Q 1 ≤ Subgroup.centralizer ({y} : Set Q) := by
    change (⊤ : Subgroup Q).lowerCentralSeries 1 ≤ _
    rw [Subgroup.top_lowerCentralSeries_one, commutator_eq_closure, Subgroup.closure_le]
    intro z hz
    obtain ⟨a, b, rfl⟩ := mem_commutatorSet_iff.mp hz
    apply Subgroup.mem_centralizer_iff_commutator_eq_one.mpr
    intro p hp
    have hp' : p = y := Set.mem_singleton_iff.mp hp
    subst p
    exact h y a b
  rw [Subgroup.mem_bot]
  exact (show Commute y x from Subgroup.mem_centralizer_iff.mp (hz hx) y (by simp)).symm.commutator_eq

/-- A class-three group with infinite cyclic third lower central term has a pair
with one nontrivial repeated commutator and the other repeated commutator trivial. -/
theorem exists_engel_pair (h : lower Q 3 = ⊥) (z : Q)
    (hz : lower Q 2 = Subgroup.zpowers z) (hinf : ¬IsOfFinOrder z) :
    ∃ a b : Q, ⁅b, ⁅a, b⁆⁆ = 1 ∧ ¬IsOfFinOrder ⁅a, ⁅a, b⁆⁆ := by
  let S := lower Q 2
  let f : Multiplicative ℤ →* S := (zpowersHom Q z).codRestrict S fun n => by
    change z ^ n.toAdd ∈ lower Q 2
    rw [hz]
    exact Subgroup.zpow_mem_zpowers _ _
  have hzinj := injective_zpow_iff_not_isOfFinOrder.mpr hinf
  have hf : Function.Bijective f := by
    refine ⟨fun a b he => hzinj (congrArg Subtype.val he), ?_⟩
    rintro ⟨a, ha⟩
    have ha' : a ∈ lower Q 2 := ha
    rw [hz] at ha'
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp ha'
    exact ⟨Multiplicative.ofAdd n, Subtype.ext hn⟩
  let e := MulEquiv.ofBijective f hf
  let t (a b c : Q) : Multiplicative ℤ := e.symm ⟨triple a b c, triple_mem_lower_two a b c⟩
  let T (a b c : Q) : ℤ := (t a b c).toAdd
  have hm (a b c d : Q) : T (a * b) c d = T a c d + T b c d := by
    change (e.symm ⟨_, _⟩).toAdd = _
    have he : (⟨triple (a * b) c d, triple_mem_lower_two (a * b) c d⟩ : S) =
        ⟨triple a c d, triple_mem_lower_two a c d⟩ * ⟨triple b c d, triple_mem_lower_two b c d⟩ :=
      Subtype.ext (triple_mul_left h a b c d)
    change (e.symm (⟨triple (a * b) c d, _⟩ : S)).toAdd = _
    rw [he, map_mul]
    rfl
  have hm' (a b c d : Q) : T a (b * c) d = T a b d + T a c d := by
    have he : (⟨triple a (b * c) d, triple_mem_lower_two a (b * c) d⟩ : S) =
        ⟨triple a b d, triple_mem_lower_two a b d⟩ * ⟨triple a c d, triple_mem_lower_two a c d⟩ :=
      Subtype.ext (triple_mul_middle h a b c d)
    change (e.symm (⟨triple a (b * c) d, _⟩ : S)).toAdd = _
    rw [he, map_mul]
    rfl
  have h1 (x y : Q) : T 1 x y = 0 := by
    have he : (⟨triple 1 x y, triple_mem_lower_two 1 x y⟩ : S) = 1 :=
      Subtype.ext (commutatorElement_one_left _)
    exact (congrArg (fun x : S => (e.symm x).toAdd) he).trans (by simp)
  have h1' (x y : Q) : T x 1 y = 0 := by
    have ht : triple x 1 y = 1 := by simp [triple]
    have he : (⟨triple x 1 y, triple_mem_lower_two x 1 y⟩ : S) = 1 := Subtype.ext ht
    exact (congrArg (fun x : S => (e.symm x).toAdd) he).trans (by simp)
  have hzero {a b c : Q} (ht : T a b c = 0) : triple a b c = 1 := by
    have h' : e.symm (⟨triple a b c, triple_mem_lower_two a b c⟩ : S) = 1 :=
      Multiplicative.toAdd.injective ht
    exact congrArg Subtype.val (e.symm.injective (h'.trans (map_one e.symm).symm))
  have hskew (a b c : Q) : T a b c + T a c b = 0 := by
    have he : (⟨triple a b c, triple_mem_lower_two a b c⟩ : S) *
        ⟨triple a c b, triple_mem_lower_two a c b⟩ = 1 := Subtype.ext (triple_swap_last h a b c)
    have hi := congrArg (fun x : S => (e.symm x).toAdd) he
    rw [map_mul, map_one] at hi
    exact hi
  have hconj (a b c d : Q) : T (a * b * a⁻¹) c d = T b c d := by
    have hi := hm a a⁻¹ c d
    rw [mul_inv_cancel, h1] at hi
    rw [hm, hm]
    omega
  have hj (a b c : Q) : T a b c + T b c a + T c a b = 0 := by
    have he :
        (⟨triple (a * b * a⁻¹) c a, triple_mem_lower_two _ _ _⟩ : S) *
          ⟨triple (c * a * c⁻¹) b c, triple_mem_lower_two _ _ _⟩ *
          ⟨triple (b * c * b⁻¹) a b, triple_mem_lower_two _ _ _⟩ =
          1 := Subtype.ext (commutatorElement_conj_commutatorElement_mul a b c)
    have hi := congrArg (fun x : S => (e.symm x).toAdd) he
    simp only [map_mul e.symm, map_one e.symm, toAdd_mul, toAdd_one] at hi
    change T (a * b * a⁻¹) c a + T (c * a * c⁻¹) b c + T (b * c * b⁻¹) a b = 0 at hi
    simp only [hconj] at hi
    omega
  have hne : ∃ x y, T x x y ≠ 0 := by
    by_contra! he
    have halt (a b c : Q) : T a b c + T b a c = 0 := by
      have h' := he (a * b) c
      simp only [hm, hm', he, zero_add, add_zero] at h'
      omega
    have hz0 : lower Q 2 = ⊥ := lower_two_eq_bot_of_triple_eq_one fun a b c => hzero (by
      have h₁ := halt a b c
      have h₂ := halt b c a
      have h₃ := hskew b a c
      have h₄ := hskew c b a
      have h₅ := hj a b c
      omega)
    have hmem : z ∈ lower Q 2 := hz.symm ▸ Subgroup.mem_zpowers z
    rw [hz0, Subgroup.mem_bot] at hmem
    exact hinf (by simp [hmem])
  have hp₁ (a b c : Q) (m : ℤ) : T (a ^ m) b c = m * T a b c := by
    let F : Q →* Multiplicative ℤ :=
      ⟨⟨fun x => t x b c, Multiplicative.toAdd.injective (h1 b c)⟩,
        fun x y => Multiplicative.toAdd.injective (hm x y b c)⟩
    simpa [F, T, toAdd_zpow, zsmul_eq_mul] using congrArg Multiplicative.toAdd (map_zpow F a m)
  have hp₂ (a b c : Q) (m : ℤ) : T a (b ^ m) c = m * T a b c := by
    let F : Q →* Multiplicative ℤ :=
      ⟨⟨fun y => t a y c, Multiplicative.toAdd.injective (h1' a c)⟩,
        fun x y => Multiplicative.toAdd.injective (hm' a x y c)⟩
    simpa [F, T, toAdd_zpow, zsmul_eq_mul] using congrArg Multiplicative.toAdd (map_zpow F b m)
  obtain ⟨x, y, hm0⟩ := hne
  let m := T x x y
  let n := T y x y
  -- Here the inner commutator uses x as its first argument and v as its second.
  -- Reversing that inner commutator lets us use linearity in the middle slot.
  have hmul_last (a b c d : Q) : T a b (c * d) = T a b c + T a b d := by
    have h₁ := hskew a b (c * d)
    have h₂ := hskew a b c
    have h₃ := hskew a b d
    rw [hm'] at h₁
    omega
  have hzpow_last (a b c : Q) (k : ℤ) : T a b (c ^ k) = k * T a b c := by
    have h₁ := hskew a b (c ^ k)
    have h₂ := hskew a b c
    rw [hp₂, show T a c b = -T a b c by omega] at h₁
    rw [mul_neg] at h₁
    omega
  have hself (a b : Q) : T a b b = 0 := by
    have he : (⟨triple a b b, triple_mem_lower_two a b b⟩ : S) = 1 :=
      Subtype.ext (by simp [triple])
    exact (congrArg (fun x : S => (e.symm x).toAdd) he).trans (by simp)
  let v := y ^ m * x ^ (-n)
  have ht (a : Q) : T a x v = m * T a x y := by
    dsimp [v]
    rw [hmul_last, hzpow_last, hzpow_last, hself, mul_zero, add_zero]
  have hT : T v x v = 0 := by
    rw [ht, show T v x y = m * n + (-n) * m by
      change T (y ^ m * x ^ (-n)) x y = _
      rw [hm, hp₁, hp₁]]
    ring
  have ha : T x x v ≠ 0 := by
    rw [ht]
    exact mul_ne_zero hm0 hm0
  refine ⟨x, v, hzero hT, ?_⟩
  intro ht'
  obtain ⟨k, hk, hp⟩ := ht'.exists_pow_eq_one
  have hr : (⟨triple x x v, triple_mem_lower_two x x v⟩ : S) ^ k = 1 := Subtype.ext hp
  have hi := congrArg (fun x : S => (e.symm x).toAdd) hr
  simp only [map_pow e.symm, map_one e.symm, toAdd_pow, toAdd_one, nsmul_eq_mul] at hi
  exact (mul_ne_zero (by exact_mod_cast (ne_of_gt hk)) ha) hi

end
end NilpotentRegister
