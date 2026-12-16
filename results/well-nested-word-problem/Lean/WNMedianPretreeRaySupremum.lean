import WNMedianPretreeCompleteness
import WNMedianPretreeGates

/-! Comparable families based at one point have suprema in the coherent
direction model, including families with no prescribed upper bound.
An order-preserving map fixing the base point fixes the supremum of
an increasing forward orbit. -/
namespace WellNestedWordProblem.Pretree.MedianPretree

open Set Function

variable {V : Type*} (T : MedianPretree V)

def RayComparable (a : V) (S : Set V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ∈ T.interval a y ∨ y ∈ T.interval a x

def RaySuprema : Prop :=
  ∀ (a : V) (S : Set V), S.Nonempty → T.RayComparable a S →
    ∃ q, (∀ x ∈ S, x ∈ T.interval a q) ∧
      ∀ z, (∀ x ∈ S, x ∈ T.interval a z) → q ∈ T.interval a z

theorem fixed_point_above_of_monotone_orbit (complete : T.RaySuprema)
    (f : V ≃ V) (pres : ∀ ⦃a b c⦄, b ∈ T.interval a c → f b ∈ T.interval (f a) (f c))
    (back : ∀ ⦃a b c⦄, b ∈ T.interval a c → f.symm b ∈ T.interval (f.symm a) (f.symm c))
    {o x : V} (base : f o = o) (step : x ∈ T.interval o (f x)) :
    ∃ q, f q = q ∧ x ∈ T.interval o q := by
  let u (n : ℕ) := f^[n] x
  have succ (n : ℕ) : u (n+1) = f (u n) := Function.iterate_succ_apply' f n x
  have next (n : ℕ) : u n ∈ T.interval o (u (n+1)) := by
    induction n with
    | zero => exact step
    | succ n ih =>
      have h := pres ih
      rwa [base, ← succ n, ← succ (n+1)] at h
  have monotone (i j : ℕ) (le : i ≤ j) : u i ∈ T.interval o (u j) := by
    induction j with
    | zero =>
      have eq : i = 0 := by omega
      subst i
      exact T.right _ _
    | succ j ih =>
      by_cases eq : i = j+1
      · rw [eq]
        exact T.right _ _
      · exact T.initial_subset (next j) (ih (by omega))
  have comparable : T.RayComparable o (range u) := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact (le_total i j).imp (monotone i j) (monotone j i)
  obtain ⟨q, upper, least⟩ := complete o (range u) (range_nonempty u) comparable
  have upperAt (n : ℕ) : u n ∈ T.interval o q := upper _ (mem_range_self n)
  have forward : q ∈ T.interval o (f q) := by
    apply least
    rintro _ ⟨n, rfl⟩
    have h := pres (upperAt n)
    rw [base, ← succ n] at h
    exact T.initial_subset h (next n)
  have left : f.symm o = o := (congrArg f.symm base).symm.trans (f.symm_apply_apply o)
  have inverse : q ∈ T.interval o (f.symm q) := by
    apply least
    rintro _ ⟨n, rfl⟩
    have h := back (upperAt (n+1))
    rwa [succ, left, f.symm_apply_apply] at h
  have reverse := pres inverse
  rw [base, f.apply_symm_apply] at reverse
  exact ⟨q, (T.antisymm forward reverse).symm, upperAt 0⟩

/-- A preserved convex class reaches toward a second fixed point
as seen from a fixed point of the original pretree. -/
theorem fixed_point_reached_through_class (complete : T.RaySuprema)
    {R : Setoid V} (full : T.Full R)
    (f : V ≃ V) (pres : ∀ ⦃a b c⦄, b ∈ T.interval a c → f b ∈ T.interval (f a) (f c))
    (back : ∀ ⦃a b c⦄, b ∈ T.interval a c → f.symm b ∈ T.interval (f.symm a) (f.symm c))
    {p : V} (fixed : f p = p) {b : Quotient R}
    (preserved : ∀ y : V, Quotient.mk R y = b → Quotient.mk R (f y) = b) :
    ∃ q x, f q = q ∧ Quotient.mk R x = b ∧ x ∈ T.interval p q := by
  obtain ⟨y, yb⟩ := Quotient.exists_rep b
  obtain ⟨x, py, yfy, pfy⟩ := T.median p y (f y)
  have xb : Quotient.mk R x = b := by
    have related : R.r y (f y) := Quotient.exact (yb.trans (preserved y yb).symm)
    exact (Quotient.sound (full related yfy)).symm.trans yb
  have mapped : f x ∈ T.interval p (f y) := fixed ▸ pres py
  rcases T.linear pfy mapped with outward | inward
  · obtain ⟨q, fq, atQ⟩ := T.fixed_point_above_of_monotone_orbit complete f pres back fixed outward
    exact ⟨q, x, fq, xb, atQ⟩
  · have home : f.symm p = p := (congrArg f.symm fixed).symm.trans (f.symm_apply_apply p)
    have step : f x ∈ T.interval p (f.symm (f x)) := by
      simpa only [Equiv.symm_apply_apply] using inward
    have doubleBack : ∀ ⦃a b c⦄, b ∈ T.interval a c →
        f.symm.symm b ∈ T.interval (f.symm.symm a) (f.symm.symm c) := pres
    obtain ⟨q, fq, atQ⟩ :=
      T.fixed_point_above_of_monotone_orbit complete f.symm back doubleBack home step
    have qFixed : f q = q := (congrArg f fq).symm.trans (f.apply_symm_apply q)
    exact ⟨q, f x, qFixed, preserved x xb, atQ⟩

#print axioms fixed_point_above_of_monotone_orbit
#print axioms fixed_point_reached_through_class

end WellNestedWordProblem.Pretree.MedianPretree

namespace WellNestedWordProblem.Pretree.Point

open Set

variable {P : Type*} {Direction : P → Type*}
variable {toward : ∀ ⦃p q : P⦄, p ≠ q → Direction p}

private theorem star_chain_maximum {D : Type*} (a : Option D) (S : Set (Option D))
    (nonempty : S.Nonempty)
    (comparable : ∀ x ∈ S, ∀ y ∈ S, StarBetween a x y ∨ StarBetween a y x) :
    ∃ y ∈ S, ∀ x ∈ S, StarBetween a x y := by
  classical
  by_cases outer : ∃ y ∈ S, y ≠ a ∧ y ≠ none
  · obtain ⟨y, hy, diff, notCentre⟩ := outer
    refine ⟨y, hy, fun x hx => ?_⟩
    rcases comparable x hx y hy with fit | farther
    · exact fit
    · have same := (farther.2.resolve_left diff).resolve_right notCentre
      rw [← same]
      exact starBetween_right _ _
  have inside (x : Option D) (hx : x ∈ S) : x = a ∨ x = none := by
    by_contra fail
    exact outer ⟨x, hx, fun e => fail (Or.inl e), fun e => fail (Or.inr e)⟩
  by_cases atCentre : none ∈ S
  · refine ⟨none, atCentre, fun x hx => ?_⟩
    rcases inside x hx with rfl | rfl
    · exact starBetween_left _ _
    · exact starBetween_right _ _
  obtain ⟨x, hx⟩ := nonempty
  have allA (y : Option D) (hy : y ∈ S) : y = a :=
    (inside y hy).resolve_right (fun e => atCentre (e ▸ hy))
  exact ⟨a, allA x hx ▸ hx, fun y hy => allA y hy ▸ starBetween_left a a⟩

theorem ray_suprema : (medianPretree toward).RaySuprema := by
  classical
  intro a S nonempty comparable
  have coordinate (p : P) :
      ∃ u ∈ S, ∀ x ∈ S, StarBetween (a.val p) (x.val p) (u.val p) := by
    let f := fun x : Point toward => x.val p
    have ordered (x : Option (Direction p)) (hx : x ∈ f '' S)
        (y : Option (Direction p)) (hy : y ∈ f '' S) :
        StarBetween (a.val p) x y ∨ StarBetween (a.val p) y x := by
      obtain ⟨x, xS, rfl⟩ := hx
      obtain ⟨y, yS, rfl⟩ := hy
      exact (comparable x xS y yS).imp (fun h => h p) (fun h => h p)
    obtain ⟨_, ⟨u, uS, rfl⟩, maximal⟩ := star_chain_maximum (a.val p) (f '' S) (nonempty.image f) ordered
    exact ⟨u, uS, fun x xS => maximal (f x) (mem_image_of_mem _ xS)⟩
  choose v vS maximum using coordinate
  let w : Point toward :=
    ⟨fun p => (v p).val p, by
      intro p q ne
      change (v p).val p = _ ∨ (v q).val q = _
      rcases comparable (v p) (vS p) (v q) (vS q) with pq | qp
      · have values : (v p).val p = (v q).val p := by
          have h := maximum p (v q) (vS q)
          have k := pq p
          grind [StarBetween]
        rw [values]
        exact (v q).property ne
      · have values : (v p).val q = (v q).val q := by
          have h := maximum q (v p) (vS p)
          have k := qp q
          grind [StarBetween]
        rw [← values]
        exact (v p).property ne⟩
  exact ⟨w, fun x xS p => maximum p x xS, fun z upper p => (upper (v p) (vS p)) p⟩

#print axioms ray_suprema

end WellNestedWordProblem.Pretree.Point
