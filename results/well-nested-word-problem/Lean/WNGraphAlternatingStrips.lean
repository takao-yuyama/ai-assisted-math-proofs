import WNGraphFiniteCuts
import Mathlib.Data.Int.LeastGreatest

/-! Alternating a sequence of nested graph shores produces a finite cut
in the quotient by the square, once the two adjacent strips are finite. -/

namespace WellNestedWordProblem.GraphEnds

open Set SimpleGraph

variable {X Y : Type}

/-- The shore where the last even index is later than the last odd index. -/
def alternatingSide (S : ℤ → Set X) : Set X :=
  {x | ∃ n : ℤ, x ∈ S (2 * n) ∧ x ∉ S (2 * n + 1)}

/-- A crossing edge of the indicated shore that reaches the two
sides between its immediate neighbours. -/
def stripCrossing (S : ℤ → Set X) (i : ℤ) (x y : X) : Prop :=
  ¬ (x ∈ S i ↔ y ∈ S i) ∧
    (x ∈ S (i - 1) ∨ y ∈ S (i - 1)) ∧ (x ∉ S (i + 1) ∨ y ∉ S (i + 1))

def stripFrontier (D : SimpleGraph X) (S : ℤ → Set X) (i : ℤ) : Set X :=
  {x | ∃ y, D.Adj x y ∧ stripCrossing S i x y}

theorem mem_antitone_int_iff_le_last {S : ℤ → Set X} (nested : Antitone S) {x : X}
    (inside : ∃ n, x ∈ S n) (outside : ∃ n, x ∉ S n) :
    ∃ last : ℤ, ∀ n, x ∈ S n ↔ n ≤ last := by
  obtain ⟨k, hk⟩ := outside
  obtain ⟨last, hl, largest⟩ := Int.exists_greatest_of_bdd
    (P := fun n => x ∈ S n) ⟨k, fun n hn => le_of_not_gt (fun late => hk (nested late.le hn))⟩ inside
  exact ⟨last, fun n => ⟨largest n, fun h => nested h hl⟩⟩

private theorem mem_alternatingSide_iff {S : ℤ → Set X} {x : X} {evenLast oddLast : ℤ}
    (even : ∀ j, x ∈ S (2 * j) ↔ j ≤ evenLast) (odd : ∀ j, x ∈ S (2 * j + 1) ↔ j ≤ oddLast) :
    x ∈ alternatingSide S ↔ oddLast < evenLast := by
  constructor
  · rintro ⟨n, hn, hm⟩
    exact lt_of_lt_of_le (lt_of_not_ge (fun h => hm ((odd n).mpr h))) ((even n).mp hn)
  · intro h
    exact ⟨evenLast, (even _).mpr le_rfl, fun hm => h.not_ge ((odd _).mp hm)⟩

variable {S : ℤ → Set X} {shift : ℤ → Equiv.Perm X}

theorem mem_alternatingSide_shift_even
    (moves : ∀ i k : ℤ, ∀ x, shift k x ∈ S (i + k) ↔ x ∈ S i) (k : ℤ) (x : X) :
    shift (2 * k) x ∈ alternatingSide S ↔ x ∈ alternatingSide S := by
  constructor
  · rintro ⟨n, hn, hm⟩
    refine ⟨n - k, ?_, ?_⟩
    · have eq : 2 * n = 2 * (n - k) + 2 * k := by omega
      exact (moves _ _ x).mp (eq ▸ hn)
    · have eq : 2 * n + 1 = (2 * (n - k) + 1) + 2 * k := by omega
      exact fun h => hm (eq.symm ▸ (moves _ _ x).mpr h)
  · rintro ⟨n, hn, hm⟩
    refine ⟨n + k, ?_, ?_⟩
    · have eq : 2 * n + 2 * k = 2 * (n + k) := by omega
      exact eq ▸ (moves _ _ x).mpr hn
    · have eq : 2 * (n + k) + 1 = (2 * n + 1) + 2 * k := by omega
      exact fun h => hm ((moves _ _ x).mp (eq ▸ h))

theorem mem_alternatingSide_shift_one
    (moves : ∀ i k : ℤ, ∀ x, shift k x ∈ S (i + k) ↔ x ∈ S i)
    (last : ∀ x, ∃ e o : ℤ, (∀ n, x ∈ S (2 * n) ↔ n ≤ e) ∧ (∀ n, x ∈ S (2 * n + 1) ↔ n ≤ o))
    (x : X) :
    shift 1 x ∈ alternatingSide S ↔ x ∉ alternatingSide S := by
  obtain ⟨e, o, even, odd⟩ := last x
  have evenNext (n : ℤ) : shift 1 x ∈ S (2 * n) ↔ n ≤ o + 1 := by
    rw [show 2 * n = (2 * (n - 1) + 1) + 1 by omega, moves, odd]
    omega
  have oddNext (n : ℤ) : shift 1 x ∈ S (2 * n + 1) ↔ n ≤ e := by
    rw [moves, even]
  rw [mem_alternatingSide_iff evenNext oddNext, mem_alternatingSide_iff even odd]
  omega

private theorem exists_stripCrossing_of_alternatingSide {x y : X}
    (last : ∀ z, ∃ e o : ℤ, (∀ n, z ∈ S (2 * n) ↔ n ≤ e) ∧ (∀ n, z ∈ S (2 * n + 1) ↔ n ≤ o))
    (hx : x ∈ alternatingSide S) (hy : y ∉ alternatingSide S) :
    ∃ i : ℤ, stripCrossing S i x y := by
  obtain ⟨ex, ox, xe, xo⟩ := last x
  obtain ⟨ey, oy, ye, yo⟩ := last y
  have orderX := (mem_alternatingSide_iff xe xo).mp hx
  have orderY := le_of_not_gt (fun h => hy ((mem_alternatingSide_iff ye yo).mpr h))
  by_cases falls : ey < ex
  · let j := max (ey + 1) (ox + 1)
    have beforeX : j ≤ ex := max_le (by omega) (by omega)
    have afterY : ey < j := lt_of_lt_of_le (by omega : ey < ey + 1) (le_max_left _ _)
    have afterOddX : ox < j := lt_of_lt_of_le (by omega : ox < ox + 1) (le_max_right _ _)
    refine ⟨2 * j, fun equal => afterY.not_ge ((ye j).mp (equal.mp ((xe j).mpr beforeX))), ?_, ?_⟩
    · rw [show 2 * j - 1 = 2 * (j - 1) + 1 by omega]
      by_cases large : ey ≤ ox
      · exact Or.inl ((xo (j - 1)).mpr (by dsimp only [j]; rw [max_eq_right (by omega)]; omega))
      · exact Or.inr ((yo (j - 1)).mpr (by dsimp only [j]; rw [max_eq_left (by omega)]; omega))
    · exact Or.inl (fun h => afterOddX.not_ge ((xo j).mp h))
  · have evenOrder := le_of_not_gt falls
    have atY : y ∈ S (2 * ex + 1) := (yo ex).mpr (evenOrder.trans orderY)
    refine ⟨2 * ex + 1, fun equal => orderX.not_ge ((xo ex).mp (equal.mpr atY)), ?_, ?_⟩
    · rw [show 2 * ex + 1 - 1 = 2 * ex by omega]
      exact Or.inl ((xe ex).mpr le_rfl)
    · rw [show 2 * ex + 1 + 1 = 2 * (ex + 1) by omega]
      exact Or.inl (fun h => (by omega : ¬ ex + 1 ≤ ex) ((xe (ex + 1)).mp h))

theorem frontier_alternatingSide_subset (D : SimpleGraph X)
    (last : ∀ x, ∃ e o : ℤ, (∀ n, x ∈ S (2 * n) ↔ n ≤ e) ∧ (∀ n, x ∈ S (2 * n + 1) ↔ n ≤ o)) :
    frontier D (alternatingSide S) ⊆ ⋃ i : ℤ, stripFrontier D S i := by
  classical
  rintro x ⟨y, adj, cross⟩
  by_cases hx : x ∈ alternatingSide S
  · obtain ⟨i, hit⟩ := exists_stripCrossing_of_alternatingSide last hx (fun hy => cross (iff_of_true hx hy))
    exact mem_iUnion.mpr ⟨i, y, adj, hit⟩
  · have hy : y ∈ alternatingSide S := by
      by_contra outside
      exact cross (iff_of_false hx outside)
    obtain ⟨i, hit, before, after⟩ := exists_stripCrossing_of_alternatingSide last hy hx
    exact mem_iUnion.mpr ⟨i, y, adj, fun equal => hit equal.symm, before.symm, after.symm⟩

private theorem image_frontier_alternatingSide_finite (D : SimpleGraph X) (π : X → Y)
    (moves : ∀ i k : ℤ, ∀ x, shift k x ∈ S (i + k) ↔ x ∈ S i)
    (adjMove : ∀ k : ℤ, ∀ {x y}, D.Adj x y → D.Adj (shift k x) (shift k y))
    (fixed : ∀ k : ℤ, ∀ x, π (shift (2 * k) x) = π x)
    (last : ∀ x, ∃ e o : ℤ, (∀ n, x ∈ S (2 * n) ↔ n ≤ e) ∧ (∀ n, x ∈ S (2 * n + 1) ↔ n ≤ o))
    (zeroStrip : (π '' stripFrontier D S 0).Finite) (oneStrip : (π '' stripFrontier D S 1).Finite) :
    (π '' frontier D (alternatingSide S)).Finite := by
  apply (zeroStrip.union oneStrip).subset
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨i, y, adj, cross, before, after⟩ := mem_iUnion.mp (frontier_alternatingSide_subset D last hx)
  let k := -(i / 2)
  let p := i % 2
  have eq : i + 2 * k = p := by dsimp [k, p]; omega
  have here (z : X) : shift (2 * k) z ∈ S p ↔ z ∈ S i := eq ▸ moves i (2 * k) z
  have earlier (z : X) : shift (2 * k) z ∈ S (p - 1) ↔ z ∈ S (i - 1) := by
    rw [show p - 1 = (i - 1) + 2 * k by omega, moves]
  have later (z : X) : shift (2 * k) z ∈ S (p + 1) ↔ z ∈ S (i + 1) := by
    rw [show p + 1 = (i + 1) + 2 * k by omega, moves]
  have image : π x ∈ π '' stripFrontier D S p := by
    refine ⟨shift (2 * k) x, ⟨shift (2 * k) y, adjMove _ adj, ?_, ?_, ?_⟩, fixed _ _⟩
    · rwa [here x, here y]
    · simpa only [earlier] using before
    · simpa only [later] using after
  have parity : p = 0 ∨ p = 1 := by dsimp [p]; omega
  exact parity.elim (fun h => Or.inl (h ▸ image)) (fun h => Or.inr (h ▸ image))

/-- The alternating shore descends to a finite cut in the quotient by
even translates. The odd translate exchanges the two shores, so both
are infinite in an infinite quotient. -/
theorem finiteCut_of_alternatingStrips (D : SimpleGraph X) (E : SimpleGraph Y) [Infinite Y]
    (π : X → Y) (deck : Equiv.Perm Y) (onto : Function.Surjective π)
    (liftEdge : ∀ {x : X} {z : Y}, E.Adj (π x) z → ∃ y, D.Adj x y ∧ π y = z)
    (moves : ∀ i k : ℤ, ∀ x, shift k x ∈ S (i + k) ↔ x ∈ S i)
    (adjMove : ∀ k : ℤ, ∀ {x y}, D.Adj x y → D.Adj (shift k x) (shift k y))
    (fixed : ∀ k : ℤ, ∀ x, π (shift (2 * k) x) = π x)
    (fibres : ∀ {x y : X}, π x = π y → ∃ k : ℤ, shift (2 * k) x = y)
    (commutes : ∀ x, π (shift 1 x) = deck (π x))
    (last : ∀ x, ∃ e o : ℤ, (∀ n, x ∈ S (2 * n) ↔ n ≤ e) ∧ (∀ n, x ∈ S (2 * n + 1) ↔ n ≤ o))
    (zeroStrip : (π '' stripFrontier D S 0).Finite) (oneStrip : (π '' stripFrontier D S 1).Finite) :
    FiniteCut E (π '' alternatingSide S) := by
  let U := π '' alternatingSide S
  have member (x : X) : π x ∈ U ↔ x ∈ alternatingSide S := by
    constructor
    · rintro ⟨y, hy, equal⟩
      obtain ⟨k, hit⟩ := fibres equal.symm
      exact (mem_alternatingSide_shift_even moves k x).mp (hit.symm ▸ hy)
    · exact mem_image_of_mem π
  have exchanges (y : Y) : deck y ∈ U ↔ y ∉ U := by
    obtain ⟨x, rfl⟩ := onto y
    rw [← commutes x, member, member, mem_alternatingSide_shift_one moves last]
  have image : deck '' U = Uᶜ := by
    ext y
    obtain ⟨x, rfl⟩ := deck.surjective y
    rw [deck.injective.mem_set_image, mem_compl_iff, exchanges, not_not]
  have left : U.Infinite := by
    intro finite
    have small : Uᶜ.Finite := image ▸ finite.image deck
    exact Set.infinite_univ (by simpa using finite.union small)
  refine ⟨left, image ▸ left.image deck.injective.injOn, ?_⟩
  apply (image_frontier_alternatingSide_finite D π moves adjMove fixed last zeroStrip oneStrip).subset
  rintro y ⟨z, adj, different⟩
  obtain ⟨x, rfl⟩ := onto y
  obtain ⟨w, edge, rfl⟩ := liftEdge adj
  exact ⟨x, ⟨w, edge, fun same => different ((member x).trans (same.trans (member w).symm))⟩, rfl⟩

end WellNestedWordProblem.GraphEnds

#print axioms WellNestedWordProblem.GraphEnds.frontier_alternatingSide_subset
#print axioms WellNestedWordProblem.GraphEnds.finiteCut_of_alternatingStrips
