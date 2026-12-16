import Mathlib.Data.Finset.Interval
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

/-! Bounded-height Simon decompositions on intervals. Repeated cuts of a
given colour determine a common idempotent on the intervals between them.
The height price is three per interior colour. -/
namespace WellNestedWordProblem.Factorization
variable {M C : Type} [Monoid M]

inductive Run (P : ℕ→ℕ→Prop) : ℕ→ℕ→Prop
  | edge {i j} : P i j → Run P i j
  | append {i k j} : Run P i k → Run P k j → Run P i j

def Fits (atom : ℕ→ℕ→Prop) (val : ℕ→ℕ→M) : ℕ→ℕ→ℕ→Prop
  | 0 => atom
  | h+1 => fun i j =>
    Fits atom val h i j ∨
    (∃ k, Fits atom val h i k ∧ Fits atom val h k j) ∨
    (∃ e : M, e*e=e ∧ Run (fun l r => Fits atom val h l r ∧ val l r=e) i j)

theorem Fits.raise {A : ℕ→ℕ→Prop} {V : ℕ→ℕ→M} {h k i j : ℕ}
    (le : h≤k) (ok : Fits A V h i j) : Fits A V k i j := by
  induction le with
  | refl => exact ok
  | step _ ih => exact Or.inl ih

private theorem run_cuts (P : ℕ→ℕ→Prop) (mark : ℕ→Prop) (a b : ℕ) (ab : a<b)
    (am : mark a) (bm : mark b)
    (step : ∀ l r, a≤l → r≤b → l<r → mark l → mark r → (∀ k,l<k → k<r → ¬mark k) → P l r) :
    Run P a b := by
  have aux (n l r : ℕ) (size : r-l=n) (left : a≤l) (right : r≤b) (lt : l<r) (ml : mark l) (mr : mark r) :
      Run P l r := by
    induction n using Nat.strong_induction_on generalizing l r with
    | h n ih =>
      by_cases split : ∃ k,l<k ∧ k<r ∧ mark k
      · obtain ⟨k,lk,kr,mk⟩ := split
        exact .append (ih (k-l) (by omega) l k rfl left (by omega) lk ml mk)
          (ih (r-k) (by omega) k r rfl (by omega) right kr mk mr)
      · exact .edge (step l r left right lt ml mr (by simpa using split))
  exact aux (b-a) a b rfl le_rfl le_rfl ab am bm

theorem of_palette [DecidableEq C] (A : ℕ→ℕ→Prop) (V : ℕ→ℕ→M) (col : ℕ→C)
    (base : ℕ) (palette : Finset C) (left right : ℕ)
    (atoms : ∀ i, left ≤ i → i < right → Fits A V base i (i+1))
    (level : ∀ c∈palette, ∃ e : M, e*e=e ∧ ∀ i j, left < i → j < right → i<j → col i=c → col j=c → V i j=e) :
    ∀ l r, left ≤ l → r ≤ right → l<r → (∀ k,l<k → k<r → col k∈palette) →
      Fits A V (base+3*palette.card) l r := by
  classical
  induction palette using Finset.induction_on with
  | empty =>
    intro l r hl hr lt inside
    have adj : r=l+1 := by
      by_contra ne
      exact Finset.notMem_empty _ (inside (l+1) (by omega) (by omega))
    subst r
    simpa using atoms l hl (by omega)
  | @insert c s nc ih =>
    obtain ⟨e,ee,ev⟩ := level c (Finset.mem_insert_self _ _)
    specialize ih (fun z hz => level z (Finset.mem_insert_of_mem hz))
    intro l r hl hr lt inside
    let h := base+3*s.card
    have goalH : base + 3*(insert c s).card = h+3 := by rw [Finset.card_insert_of_notMem nc]; dsimp [h]; omega
    rw [goalH]
    have piece (i j : ℕ) (li : l ≤ i) (jr : j≤r) (ij : i<j)
        (gap : ∀ k,i<k → k<j → col k≠c) : Fits A V h i j := by
      apply ih i j (by omega) (by omega) ij
      intro k ik kj
      exact (Finset.mem_insert.mp (inside k (by omega) (by omega))).resolve_left (gap k ik kj)
    let cuts := (Finset.Ioo l r).filter (fun k => col k=c)
    by_cases nonempty : cuts.Nonempty
    · let a := cuts.min' nonempty
      let b := cuts.max' nonempty
      have ma : a∈cuts := cuts.min'_mem nonempty
      have mb : b∈cuts := cuts.max'_mem nonempty
      have ha := Finset.mem_filter.mp ma
      have hb := Finset.mem_filter.mp mb
      have ar := Finset.mem_Ioo.mp ha.1
      have br := Finset.mem_Ioo.mp hb.1
      have ab : a≤b := Finset.min'_le _ _ mb
      have first := piece l a le_rfl ar.2.le ar.1 (by
        intro k lk ka eq; have mk : k∈cuts := Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨lk,by omega⟩,eq⟩
        have ak : a≤k := Finset.min'_le _ _ mk; omega)
      have last := piece b r br.1.le le_rfl br.2 (by
        intro k bk kr eq; have mk : k∈cuts := Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨by omega,kr⟩,eq⟩
        have kb : k≤b := Finset.le_max' _ _ mk; omega)
      rcases ab.eq_or_lt with same | less
      · rw [←same] at last
        exact Fits.raise (by omega : h+1≤h+3) (Or.inr (Or.inl ⟨a,first,last⟩))
      · have run := run_cuts (fun i j => Fits A V h i j ∧ V i j=e) (fun i => col i=c) a b less ha.2 hb.2 (by
          intro i j ai jb ij mi mj gap
          exact ⟨piece i j (by omega) (by omega) ij gap,ev i j (by omega) (by omega) ij mi mj⟩)
        have mid : Fits A V (h+1) a b := Or.inr (Or.inr ⟨e,ee,run⟩)
        have front : Fits A V (h+2) l b := Or.inr (Or.inl ⟨a,Or.inl first,mid⟩)
        exact Or.inr (Or.inl ⟨b,front,Fits.raise (by omega) last⟩)
    · apply Fits.raise (by omega : h≤h+3)
      exact piece l r le_rfl le_rfl lt (by
        intro k lk kr eq
        exact nonempty ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨lk,kr⟩,eq⟩⟩)

#print axioms of_palette
end WellNestedWordProblem.Factorization
