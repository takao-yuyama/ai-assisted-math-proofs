import Edt0lWordProblem.Definitions
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Fintype.Basic

namespace Edt0lWordProblem

/-- A finite word alphabet evaluating onto an infinite group contains two distinct letters. -/
theorem nontrivial_of_freeMonoid_surjective {G X : Type u} [Group G] [Infinite G]
    (ev : FreeMonoid X →* G) (hs : Function.Surjective ev) : Nontrivial X := by
  rcases subsingleton_or_nontrivial X with hX | hX
  · cases isEmpty_or_nonempty X with
    | inl h =>
      have word_one (w : FreeMonoid X) : ev w = 1 := by
        induction w using FreeMonoid.inductionOn with
        | one => exact map_one _
        | of a => exact isEmptyElim a
        | mul a b ha hb => simp [ha, hb]
      have : Finite G := Finite.of_surjective (fun _ : Unit => (1 : G)) (fun g => by
        obtain ⟨w, rfl⟩ := hs g
        exact ⟨(), (word_one w).symm⟩)
      exact False.elim (not_finite G)
    | inr h =>
      obtain ⟨x⟩ := h
      let g := ev (FreeMonoid.of x)
      have word_pow (w : FreeMonoid X) : ∃ n : ℕ, ev w = g ^ n := by
        induction w using FreeMonoid.inductionOn with
        | one => exact ⟨0, by simp⟩
        | of a =>
          rw [Subsingleton.elim a x]
          exact ⟨1, (pow_one g).symm⟩
        | mul a b ha hb =>
          obtain ⟨i, hi⟩ := ha
          obtain ⟨j, hj⟩ := hb
          exact ⟨i + j, by rw [map_mul, hi, hj, pow_add]⟩
      obtain ⟨w, hw⟩ := hs g⁻¹
      obtain ⟨n, hn⟩ := word_pow w
      have horder : IsOfFinOrder g :=
        isOfFinOrder_iff_pow_eq_one.mpr ⟨n + 1, Nat.succ_pos _, by
          rw [pow_succ, ← hn, hw, inv_mul_cancel]⟩
      have : Finite G := Finite.of_surjective (fun i : Fin (orderOf g) => g ^ i.val) (fun y => by
        obtain ⟨w, rfl⟩ := hs y
        obtain ⟨m, hm⟩ := word_pow w
        exact ⟨⟨m % orderOf g, Nat.mod_lt m horder.orderOf_pos⟩,
          (pow_mod_orderOf g m).trans hm.symm⟩)
      exact False.elim (not_finite G)
  · exact hX

end Edt0lWordProblem
