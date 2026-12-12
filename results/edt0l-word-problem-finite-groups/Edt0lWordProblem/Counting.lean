import Edt0lWordProblem.TreeWords
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

/-!
# Counting labels by exchanging two partial derivations

The interface `Exchange` records exactly what this argument uses about
derivations. In particular, the labels must certify pointwise exchange.
One way to arrange this is to record the nonterminal together with the ordered
endpoint pairs of all components, including the insertion cuts of empty ones.
-/

namespace Edt0lWordProblem

universe u v w

variable {X : Type u} {G : Type v} [Group G] {ev : FreeMonoid X →* G}
  {B : Type w} {n m N D r C : ℕ}

abbrev UnitWord (ev : FreeMonoid X →* G) (N : ℕ) :=
  {w : List X // w.length = N ∧ ev (FreeMonoid.ofList w) = 1}

/-- A choice of derivation of each identity word of length `N`, with a
record at each stage allowing exchanges between derivations. -/
structure Exchange (ev : FreeMonoid X →* G) (N D r C : ℕ) where
  sweep : UnitWord ev N → Sweep N D r
  record : UnitWord ev N → ℕ → Fin C
  splice : ∀ x y t u, record x t = record y u → ∀ z : List X,
    (∀ p, (sweep x).Seen t p → z[p]? = x.val[p]?) →
    (∀ p, ¬ (sweep x).Seen t p → z[p]? = y.val[p]?) →
    ev (FreeMonoid.ofList z) = 1

private theorem same_outside (P Q U V : List X) (hl : U.length = V.length)
    (p : ℕ) (hout : p < P.length ∨ P.length + U.length ≤ p) :
    (P ++ U ++ Q)[p]? = (P ++ V ++ Q)[p]? := by
  simp only [List.getElem?_append, List.length_append, hl]
  split
  · split
    · rfl
    · omega
  · rfl

private theorem recover (c : Blocks ev B n) (x y : B) (P Q R : List X)
    (hx : ev (FreeMonoid.ofList (P ++ c.pos x ++ Q ++ c.neg x ++ R)) = 1)
    (hy : ev (FreeMonoid.ofList (P ++ c.pos x ++ Q ++ c.neg y ++ R)) = 1) :
    x = y := by
  have h := hx.trans hy.symm
  simp only [FreeMonoid.ofList_append, map_mul] at h
  have e := mul_left_cancel (mul_right_cancel h)
  rw [c.inverse, c.inverse] at e
  exact c.distinct (inv_injective e)

private theorem exchange_unique (c : Blocks ev B n) (hn : 0 < n)
    (E : Exchange ev N D r C) (x y : UnitWord ev N) (t u : ℕ)
    (eq : E.record x t = E.record y u)
    (i j : B) (P Q R : List X)
    (hx : x.val = P ++ c.pos i ++ Q ++ c.neg i ++ R)
    (hy : y.val = P ++ c.pos j ++ Q ++ c.neg j ++ R)
    (sep : (E.sweep x).Separated t n P.length (P.length + n + Q.length + n)) :
    i = j := by
  have left : ∀ p, P.length ≤ p → p < P.length+n →
      ((E.sweep x).Seen t p ↔ (E.sweep x).Seen t P.length) := by
    intro p hp hp'
    let q := P.length + n + Q.length
    exact (sep p q hp hp' (by dsimp [q]; omega) (by dsimp [q]; omega)).trans
      (sep P.length q le_rfl (by omega) (by dsimp [q]; omega) (by dsimp [q]; omega)).symm
  have right : ∀ p, P.length + n + Q.length ≤ p → p < P.length + n + Q.length + n →
      ((E.sweep x).Seen t P.length ↔ ¬ (E.sweep x).Seen t p) := by
    intro p hp hp'
    exact sep P.length p le_rfl (by omega) (by omega) hp'
  have pos := fun i j => (c.pos_len i).trans (c.pos_len j).symm
  have neg := fun i j => (c.neg_len i).trans (c.neg_len j).symm
  by_cases caseL : (E.sweep x).Seen t P.length
  · apply recover c i j P Q R (hx ▸ x.property.2)
    apply E.splice x y t u eq
    · intro p h
      rw [hx]
      apply same_outside _ _ _ _ (neg j i)
      simp only [List.length_append, c.pos_len, c.neg_len]
      by_contra bad
      exact (right p (by omega) (by omega)).mp caseL h
    · intro p h
      rw [hy]
      have out : p < P.length ∨ P.length + (c.pos i).length ≤ p := by
        rw [c.pos_len]
        by_contra bad
        exact h ((left p (by omega) (by omega)).mpr caseL)
      simpa only [List.append_assoc] using same_outside P (Q ++ c.neg j ++ R) _ _ (pos i j) p out
  · symm
    apply recover c j i P Q R (hy ▸ y.property.2)
    apply E.splice x y t u eq
    · intro p h
      rw [hx]
      have out : p < P.length ∨ P.length + (c.pos j).length ≤ p := by
        rw [c.pos_len]
        by_contra bad
        exact caseL ((left p (by omega) (by omega)).mp h)
      simpa only [List.append_assoc] using same_outside P (Q ++ c.neg i ++ R) _ _ (pos j i) p out
    · intro p h
      rw [hy]
      apply same_outside _ _ _ _ (neg i j)
      simp only [List.length_append, c.pos_len, c.neg_len]
      by_contra bad
      exact caseL ((right p (by omega) (by omega)).mpr h)

/-- Encode one extra label in the chosen slot. The record and the remaining
slots determine the old label, so the encoding is injective. -/
private theorem count_assignments [Fintype B]
    (pick : (Fin m → B) → Fin m) (code : (Fin m → B) → Fin C)
    (unique : ∀ f g, code f = code g → Blocks.Agree f g (pick f) → f (pick f) = g (pick f)) :
    Fintype.card B ≤ m * C := by
  classical
  cases isEmpty_or_nonempty B with
  | inl h => simp
  | inr h =>
    let pack : B × (Fin m → B) → (Fin m × Fin C) × (Fin m → B) :=
      fun ⟨b,f⟩ => ((pick f, code f), Function.update f (pick f) b)
    have inj : Function.Injective pack := by
      rintro ⟨b,f⟩ ⟨d,g⟩ e
      simp only [pack, Prod.mk.injEq] at e
      obtain ⟨⟨ei, ec⟩, ef⟩ := e
      rw [← ei] at ef
      have same : Blocks.Agree f g (pick f) := by
        intro j hj
        simpa only [Function.update_of_ne hj] using congrFun ef j
      have fg : f = g := by
        funext j
        by_cases hj : j = pick f
        · rw [hj, unique f g ec same]
        · exact same j hj
      have bd : b = d := by simpa using congrFun ef (pick f)
      rw [fg, bd]
    have hc := Fintype.card_le_of_injective pack inj
    simp only [Fintype.card_prod, Fintype.card_fin] at hc
    exact Nat.le_of_mul_le_mul_right hc Fintype.card_pos

/-- For blocks longer than the step bound, a bounded-width derivation and
exchange records imply a bound on the number of distinct labels. -/
theorem Exchange.card_le [Fintype B] (c : Blocks ev B n) (hn : D < n)
    (E : Exchange ev (vertices r * (n+n)) D r C) :
    Fintype.card B ≤ vertices r * C := by
  classical
  obtain ⟨F, len, unit, tree⟩ := c.exists_words r
  let x := fun f => (⟨F f, len f, unit f⟩ : UnitWord ev (vertices r * (n+n)))
  have good : ∀ f, ∃ i : Fin (vertices r), ∃ t : ℕ, ∀ g u,
      E.record (x f) t = E.record (x g) u → Blocks.Agree f g i → f i = g i := by
    intro f
    obtain ⟨a,b,⟨i,h⟩,t,sep⟩ := (E.sweep (x f)).exists_separated hn tree
    refine ⟨i,t,?_⟩
    intro g u eq agree
    obtain ⟨P,Q,R,hp,hq,hf,hg⟩ := h f g agree
    subst a b
    exact exchange_unique c (by omega) E (x f) (x g) t u eq (f i) (g i) P Q R hf hg sep
  choose pick t h using good
  exact count_assignments pick (fun f => E.record (x f) (t f)) (fun f g => h f g (t g))

end Edt0lWordProblem
