import Edt0lWordProblem.Counting
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Ring

/-!
# Polynomial growth from exchanges on finite alphabets

For a given finite set of group elements, we use a positive and a negative
copy and an identity letter. Padding by identity letters allows the counting
argument to apply directly to balls, including those of small radius.
-/

namespace Edt0lWordProblem

open scoped Pointwise

universe u

variable {G : Type u} [Group G]

/-- A uniform width and step bound for each alphabet, together with a
polynomial bound on the number of records at each word length. -/
def HasPolynomialExchange (G : Type u) [Group G] : Prop :=
  ∀ (X : Type u) [Finite X] (ev : FreeMonoid X →* G),
    ∃ D r C d : ℕ, ∀ N : ℕ, Nonempty (Exchange ev N D r (C * (N+1)^d))

private abbrev Alphabet (S : Finset G) := Option (S ⊕ S)

private def letter (S : Finset G) : Alphabet S → G
  | none => 1
  | some (.inl x) => x.val
  | some (.inr x) => x.val⁻¹

private theorem representatives [DecidableEq G] (S : Finset G) (D n : ℕ)
    (g : G) (hg : g ∈ S ^ n) :
    ∃ u v : List (Alphabet S), u.length = D+1+n ∧ v.length = D+1+n ∧
      FreeMonoid.lift (letter S) (FreeMonoid.ofList u) = g ∧
      FreeMonoid.lift (letter S) (FreeMonoid.ofList v) = g⁻¹ := by
  induction n generalizing g with
  | zero =>
    rw [pow_zero, Finset.mem_one] at hg
    subst g
    refine ⟨List.replicate (D+1) none, List.replicate (D+1) none, ?_⟩
    simp [FreeMonoid.lift_ofList, letter]
  | succ n ih =>
    rw [pow_succ] at hg
    obtain ⟨x,hx,y,hy,rfl⟩ := Finset.mem_mul.mp hg
    obtain ⟨u,v,hu,hv,eu,ev⟩ := ih x hx
    refine ⟨u ++ [some (.inl ⟨y,hy⟩)], some (.inr ⟨y,hy⟩) :: v, ?_⟩
    simp only [List.length_append, List.length_cons, List.length_nil, hu, hv,
      FreeMonoid.ofList_append, FreeMonoid.ofList_nil, mul_one, FreeMonoid.ofList_cons,
      map_mul, FreeMonoid.lift_eval_of, eu, ev, letter, mul_inv_rev]
    exact ⟨by omega, by omega, trivial, trivial⟩

/-- The cardinalities of powers of every finite set admit a polynomial bound. -/
theorem HasPolynomialExchange.pow_card_le [DecidableEq G]
    (H : HasPolynomialExchange G) (S : Finset G) :
    ∃ A d : ℕ, ∀ n : ℕ, (S ^ n).card ≤ A * (n+1)^d := by
  obtain ⟨D,r,C,d,H⟩ := H (Alphabet S) (FreeMonoid.lift (letter S))
  let m := vertices r
  let K := m * (D+1+(D+1)) + 1
  refine ⟨m * C * K^d, d, ?_⟩
  intro n
  let b := D+1+n
  have rep := fun x : ↥(S ^ n) => representatives S D n x.val x.property
  choose pos neg hpos hneg epos eneg using rep
  let c : Blocks (FreeMonoid.lift (letter S)) ↥(S ^ n) b :=
    { pos := pos, neg := neg, pos_len := hpos, neg_len := hneg
      inverse := fun x => by rw [eneg,epos]
      distinct := by
        intro x y h
        dsimp only at h
        rw [epos, epos] at h
        exact Subtype.ext h }
  obtain ⟨E⟩ := H (m * (b+b))
  have estimate := E.card_le c (by dsimp [b]; omega)
  rw [Fintype.card_coe] at estimate
  have upper : m * (b+b) + 1 ≤ K * (n+1) := by
    dsimp [K, b]
    calc
      _ ≤ m * (D + 1 + n + (D + 1 + n)) + 1 + (2 * m * D * n + n) :=
        Nat.le_add_right _ _
      _ = _ := by ring
  refine estimate.trans ?_
  rw [Nat.mul_assoc (m * C), ← Nat.mul_pow, Nat.mul_assoc m C]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left upper d))

end Edt0lWordProblem
