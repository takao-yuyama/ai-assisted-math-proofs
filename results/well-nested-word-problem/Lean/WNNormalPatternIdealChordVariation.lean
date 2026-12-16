import WNNormalPatternIdealFirstVariation
import WNNormalPatternIdealUncrossing
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! The length of a chord is jointly differentiable in its two endpoint
coordinates. At a shared endpoint the first-order effect of re-pairing
two chords involves only the difference of the two endpoint velocities
and the difference of the two first variations there. -/

namespace WellNestedWordProblem.Geometry.NormalPattern.IdealTriangle

open Filter Set WellNestedWordProblem.Geometry.NormalPattern.IdealTriangle.Projective
open scoped UpperHalfPlane Topology

noncomputable section

/-- Use signed arclength from the midpoint as coordinate on an open side. -/
def DirectedSide.pointAtArclength (s : DirectedSide) (r : ℝ) : ℍ :=
  s.point (positionAtArclength r)

theorem positionAtArclength_strictMono : StrictMono positionAtArclength := by
  intro r q lt
  change Real.exp r / (1 + Real.exp r) < Real.exp q / (1 + Real.exp q)
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith only [Real.exp_lt_exp.mpr lt]

theorem sideCoordinate_strictMono : StrictMono sideCoordinate := by
  intro p q lt
  apply positionAtArclength_strictMono.lt_iff_lt.mp
  simpa only [positionAtArclength_sideCoordinate] using lt

private theorem Side.point_ne_point_of_ne {s t : Side} (different : s ≠ t)
    (p q : Ioo (0 : ℝ) 1) : s.point p ≠ t.point q := by
  intro same
  have eq := congrArg UpperHalfPlane.re same
  cases s with
  | semicircle =>
    cases t with
    | semicircle => exact different rfl
    | vertical b =>
      change Projective.sideParameter p.val = (if b then 1 else 0) at eq
      have range := Projective.sideParameter_mem p.property
      cases b <;> simp at eq <;> linarith [range.1, range.2]
  | vertical b =>
    cases t with
    | semicircle =>
      change (if b then 1 else 0) = Projective.sideParameter q.val at eq
      have range := Projective.sideParameter_mem q.property
      cases b <;> simp at eq <;> linarith [range.1, range.2]
    | vertical c =>
      change (if b then (1 : ℝ) else 0) = (if c then 1 else 0) at eq
      cases b <;> cases c
      all_goals first | exact different rfl | norm_num at eq

theorem DirectedSide.pointAtArclength_ne_of_side_ne {s t : DirectedSide} (different : s.side ≠ t.side)
    (r q : ℝ) : s.pointAtArclength r ≠ t.pointAtArclength q :=
  s.side.point_ne_point_of_ne different _ _

theorem DirectedSide.cornerPair_eq_of_side_eq {s t : DirectedSide} (same : s.side = t.side) :
    ({s.first, s.last} : Finset Corner) = {t.first, t.last} := by
  have ends (d : DirectedSide) : ({d.first, d.last} : Finset Corner) = {d.side.first, d.side.last} := by
    cases d with
    | mk side reversed =>
      cases reversed <;> simp [DirectedSide.first, DirectedSide.last, Finset.pair_comm]
  rw [ends s, ends t, same]

private theorem DirectedSide.differentiableAt_pointAtArclength_coords (s : DirectedSide) (r : ℝ) :
    DifferentiableAt ℝ (fun t => (s.pointAtArclength t).re) r ∧
      DifferentiableAt ℝ (fun t => (s.pointAtArclength t).im) r := by
  let p (t : ℝ) := if s.reversed then DirectedSide.reversePosition (positionAtArclength t)
    else positionAtArclength t
  let q (t : ℝ) : ℝ := (p t).val
  have differentiableBase : DifferentiableAt ℝ (fun t => (positionAtArclength t).val) r := by
    change DifferentiableAt ℝ (fun t => Real.exp t / (1 + Real.exp t)) r
    exact Real.differentiable_exp.differentiableAt.div
      ((differentiableAt_const _).add Real.differentiable_exp.differentiableAt) (by positivity)
  have differentiableQ : DifferentiableAt ℝ q r := by
    by_cases reverse : s.reversed = true
    · have diff : DifferentiableAt ℝ (fun t => 1 - (positionAtArclength t).val) r :=
        (differentiableAt_const (1 : ℝ)).sub differentiableBase
      simpa only [q, p, reverse, ite_true, DirectedSide.reversePosition_val] using diff
    · simpa only [q, p, ite_eq_right reverse] using differentiableBase
  have oneLess : DifferentiableAt ℝ (fun t => 1 - q t) r :=
    (differentiableAt_const _).sub differentiableQ
  change DifferentiableAt ℝ (fun t => (s.side.point (p t)).re) r ∧
    DifferentiableAt ℝ (fun t => (s.side.point (p t)).im) r
  cases h : s.side with
  | semicircle =>
    change DifferentiableAt ℝ (fun t => q t ^ 2 / (q t ^ 2 + (1 - q t) ^ 2)) r ∧
      DifferentiableAt ℝ (fun t => q t * (1 - q t) / (q t ^ 2 + (1 - q t) ^ 2)) r
    have denominator : 0 < q r ^ 2 + (1 - q r) ^ 2 :=
      add_pos_of_pos_of_nonneg (sq_pos_of_pos (p r).property.1) (sq_nonneg _)
    have diff := (differentiableQ.pow 2).add (oneLess.pow 2)
    exact ⟨(differentiableQ.pow 2).div diff denominator.ne',
      (differentiableQ.mul oneLess).div diff denominator.ne'⟩
  | vertical b =>
    change DifferentiableAt ℝ (fun _ : ℝ => if b then (1 : ℝ) else 0) r ∧
      DifferentiableAt ℝ (fun t => q t / (1 - q t)) r
    exact ⟨differentiableAt_const _, differentiableQ.div oneLess (sub_pos.mpr (p r).property.2).ne'⟩

/-- Chord length in signed arclength coordinates on its two sides. -/
def chordLengthAtArclength (s t : DirectedSide) (r : ℝ × ℝ) : ℝ :=
  dist (s.pointAtArclength r.1) (t.pointAtArclength r.2)

theorem differentiableAt_chordLengthAtArclength {s t : DirectedSide} (different : s.side ≠ t.side)
    (r : ℝ × ℝ) : DifferentiableAt ℝ (chordLengthAtArclength s t) r := by
  let p (z : ℝ × ℝ) := s.pointAtArclength z.1
  let q (z : ℝ × ℝ) := t.pointAtArclength z.2
  let cosine (z : ℝ × ℝ) :=
    ((p z).re - (q z).re) ^ 2 + (p z).im ^ 2 + (q z).im ^ 2
  let normalized (z : ℝ × ℝ) := cosine z / (2 * (p z).im * (q z).im)
  have pReal : DifferentiableAt ℝ (fun z => (p z).re) r :=
    (s.differentiableAt_pointAtArclength_coords r.1).1.comp r differentiableAt_fst
  have pImag : DifferentiableAt ℝ (fun z => (p z).im) r :=
    (s.differentiableAt_pointAtArclength_coords r.1).2.comp r differentiableAt_fst
  have qReal : DifferentiableAt ℝ (fun z => (q z).re) r :=
    (t.differentiableAt_pointAtArclength_coords r.2).1.comp r differentiableAt_snd
  have qImag : DifferentiableAt ℝ (fun z => (q z).im) r :=
    (t.differentiableAt_pointAtArclength_coords r.2).2.comp r differentiableAt_snd
  have denominator : DifferentiableAt ℝ (fun z : ℝ × ℝ => 2 * (p z).im * (q z).im) r :=
    ((differentiableAt_const (2 : ℝ)).mul pImag).mul qImag
  have numerator : DifferentiableAt ℝ cosine r :=
    (((pReal.sub qReal).pow 2).add (pImag.pow 2)).add (qImag.pow 2)
  have nonzero : (2 : ℝ) * (p r).im * (q r).im ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (p r).im_pos.ne') (q r).im_pos.ne'
  have inverse : DifferentiableAt ℝ (fun z => (2 * (p z).im * (q z).im)⁻¹) r :=
    (differentiableAt_inv nonzero).comp r denominator
  have diff : DifferentiableAt ℝ normalized r := by
    change DifferentiableAt ℝ (fun z => cosine z / (2 * (p z).im * (q z).im)) r
    simp only [div_eq_mul_inv]
    exact numerator.mul inverse
  have cosh_eq (z : ℝ × ℝ) : Real.cosh (chordLengthAtArclength s t z) = normalized z := by
    rw [chordLengthAtArclength, UpperHalfPlane.cosh_dist']
  have far : 0 < chordLengthAtArclength s t r :=
    dist_pos.mpr (s.pointAtArclength_ne_of_side_ne different _ _)
  have larger : normalized r ∈ Ioi (1 : ℝ) := by
    rw [← cosh_eq]
    exact Real.one_lt_cosh.mpr far.ne'
  have formula : chordLengthAtArclength s t = Real.arcosh ∘ normalized := by
    funext z
    change _ = Real.arcosh (normalized z)
    rw [← cosh_eq]
    exact (Real.arcosh_cosh (show 0 ≤ chordLengthAtArclength s t z from dist_nonneg)).symm
  rw [formula]
  exact (Real.differentiableAt_arcosh larger).comp r diff

private theorem DirectedSide.exists_between (s : DirectedSide) :
    ∃ i j, ∃ ne : i ≠ j, DirectedSide.between i j ne = s := by
  obtain ⟨side, r⟩ := s
  cases side with
  | semicircle =>
    cases r
    · exact ⟨.zero, .one, by decide, rfl⟩
    · exact ⟨.one, .zero, by decide, rfl⟩
  | vertical b =>
    cases b <;> cases r
    · exact ⟨.zero, .infinity, by decide, rfl⟩
    · exact ⟨.infinity, .zero, by decide, rfl⟩
    · exact ⟨.one, .infinity, by decide, rfl⟩
    · exact ⟨.infinity, .one, by decide, rfl⟩

private theorem DirectedSide.exists_position_of_side_eq {s t : DirectedSide} (same : s.side = t.side)
    (p : Ioo (0 : ℝ) 1) : ∃ q, s.point q = t.point p := by
  obtain ⟨d, swapD⟩ := s
  obtain ⟨e, swapE⟩ := t
  change d = e at same
  subst e
  cases swapD <;> cases swapE
  · exact ⟨p, rfl⟩
  · exact ⟨reversePosition p, rfl⟩
  · exact ⟨reversePosition p, congrArg d.point (reversePosition_reversePosition p)⟩
  · exact ⟨p, rfl⟩

private theorem exists_third_corner {i j : Corner} (ne : i ≠ j) : ∃ k : Corner, i ≠ k ∧ k ≠ j := by
  cases i <;> cases j
  all_goals first
    | exact (ne rfl).elim
    | exact ⟨.zero, by decide, by decide⟩
    | exact ⟨.one, by decide, by decide⟩
    | exact ⟨.infinity, by decide, by decide⟩

private theorem other_side_cases {i j k : Corner} (ij : i ≠ j) (ik : i ≠ k) (kj : k ≠ j)
    (s : Side) (different : s ≠ (DirectedSide.between i j ij).side) :
    (DirectedSide.between i k ik).side = s ∨ (DirectedSide.between k j kj).side = s := by
  cases i <;> cases j <;> cases k <;> try contradiction
  all_goals
    cases s with
    | semicircle => first | exact (different rfl).elim | exact Or.inl rfl | exact Or.inr rfl
    | vertical b => cases b <;> first | exact (different rfl).elim | exact Or.inl rfl | exact Or.inr rfl

/-- At a common endpoint on a directed side, distinct far endpoints
on the other two sides give different length derivatives. -/
theorem chord_derivatives_ne_of_distinct_far_endpoints {s a b : DirectedSide}
    (sa : s.side ≠ a.side) (sb : s.side ≠ b.side) (r u w : ℝ)
    (different : a.pointAtArclength u ≠ b.pointAtArclength w) :
    deriv (fun x => chordLengthAtArclength s a (x, u)) r ≠
      deriv (fun x => chordLengthAtArclength s b (x, w)) r := by
  obtain ⟨i, j, ij, rfl⟩ := s.exists_between
  obtain ⟨k, ik, kj⟩ := exists_third_corner ij
  let left := DirectedSide.between i k ik
  let right := DirectedSide.between k j kj
  have onSide {d : DirectedSide} (separate : d.side ≠ (DirectedSide.between i j ij).side) (t : ℝ) :
      (∃ p, left.point p = d.pointAtArclength t) ∨ (∃ p, right.point p = d.pointAtArclength t) :=
    (other_side_cases ij ik kj d.side separate).imp
      (fun hit => DirectedSide.exists_position_of_side_eq hit (positionAtArclength t))
      (fun hit => DirectedSide.exists_position_of_side_eq hit (positionAtArclength t))
  change deriv (movingChordLength ij (a.pointAtArclength u)) r ≠
    deriv (movingChordLength ij (b.pointAtArclength w)) r
  have rule := (directed_firstVariation ij ik kj r).2.2
  rcases onSide sa.symm u with ⟨p, hp⟩ | ⟨p, hp⟩ <;> rcases onSide sb.symm w with ⟨q, hq⟩ | ⟨q, hq⟩
  all_goals rw [← hp, ← hq] at different ⊢
  · intro equal
    exact different (congrArg left.point (rule.1.injective equal))
  · exact (rule.2.2 p q).ne'
  · exact (rule.2.2 q p).ne
  · intro equal
    exact different (congrArg right.point (rule.2.1.injective equal))


private theorem chordsCross_of_exchange_shorter_from_corner {i j k : Corner} (ij : i ≠ j)
    (ik : i ≠ k) (jk : j ≠ k) (x y u w : Ioo (0 : ℝ) 1) :
    let S := DirectedSide.between i j ij
    let T := DirectedSide.between i k ik
    dist (S.point y) (T.point u) + dist (S.point x) (T.point w) <
        dist (S.point x) (T.point u) + dist (S.point y) (T.point w) →
      ChordsCross (S.point x) (T.point u) (S.point y) (T.point w) := by
  let S := DirectedSide.between i j ij
  let T := DirectedSide.between i k ik
  have ascending {x y u w : Ioo (0 : ℝ) 1} (near : x < y)
      (saving : dist (S.point y) (T.point u) + dist (S.point x) (T.point w) <
        dist (S.point x) (T.point u) + dist (S.point y) (T.point w)) :
      ChordsCross (S.point x) (T.point u) (S.point y) (T.point w) := by
    have far : w < u := by
      apply lt_of_not_ge
      intro order
      have sorted := dist_sum_sort_from_corner ij ik jk x y w u
      have wrong : dist (S.point x) (T.point u) + dist (S.point y) (T.point w) ≤
          dist (S.point y) (T.point u) + dist (S.point x) (T.point w) := by
        simpa only [min_eq_left near.le, max_eq_right near.le, min_eq_right order,
          max_eq_left order, add_comm] using sorted
      exact saving.not_ge wrong
    exact chordsCross_of_opposite_orders_from_corner ij ik jk near far
  dsimp only
  intro shorter
  rcases lt_trichotomy x y with lt | eq | gt
  · exact ascending lt shorter
  · rw [eq] at shorter
    exact (lt_irrefl _ shorter).elim
  · exact (ascending (u := w) (w := u) gt (by simpa only [add_comm] using shorter)).symm

private theorem chordsCross_of_exchange_shorter_on_common_side {i j k : Corner} (ij : i ≠ j)
    (ik : i ≠ k) (kj : k ≠ j) (x y u w : Ioo (0 : ℝ) 1) :
    let S := DirectedSide.between i j ij
    let T := DirectedSide.between i k ik
    let U := DirectedSide.between k j kj
    dist (S.point y) (T.point u) + dist (S.point x) (U.point w) <
        dist (S.point x) (T.point u) + dist (S.point y) (U.point w) →
      ChordsCross (S.point x) (T.point u) (S.point y) (U.point w) := by
  let S := DirectedSide.between i j ij
  let T := DirectedSide.between i k ik
  let U := DirectedSide.between k j kj
  dsimp only
  intro shorter
  have reverse : y < x := by
    apply lt_of_not_ge
    intro order
    have sorted := dist_sum_sort_on_common_side ik ij kj y x u w
    have wrong : dist (S.point x) (T.point u) + dist (S.point y) (U.point w) ≤
        dist (S.point y) (T.point u) + dist (S.point x) (U.point w) := by
      simpa only [min_eq_right order, max_eq_left order] using sorted
    exact shorter.not_ge wrong
  exact chordsCross_of_reversed_order_on_common_side ik ij kj u w reverse

/-- For endpoints on the sides of an ideal triangle, a strict saving
from exchanging two points on a common side witnesses a transverse
intersection of the original chords. -/
theorem chordsCross_of_exchange_shorter {s a b : DirectedSide}
    (sa : s.side ≠ a.side) (sb : s.side ≠ b.side) {x y u w : Ioo (0 : ℝ) 1}
    (shorter : dist (s.point y) (a.point u) + dist (s.point x) (b.point w) <
      dist (s.point x) (a.point u) + dist (s.point y) (b.point w)) :
    ChordsCross (s.point x) (a.point u) (s.point y) (b.point w) := by
  obtain ⟨i, j, ij, rfl⟩ := s.exists_between
  obtain ⟨k, ik, kj⟩ := exists_third_corner ij
  let left := DirectedSide.between i k ik
  let right := DirectedSide.between k j kj
  have onSide {d : DirectedSide} (separate : d.side ≠ (DirectedSide.between i j ij).side)
      (t : Ioo (0 : ℝ) 1) :
      (∃ p, left.point p = d.point t) ∨ (∃ p, right.point p = d.point t) :=
    (other_side_cases ij ik kj d.side separate).imp
      (fun hit => DirectedSide.exists_position_of_side_eq hit t)
      (fun hit => DirectedSide.exists_position_of_side_eq hit t)
  rcases onSide sa.symm u with ⟨p, hp⟩ | ⟨p, hp⟩ <;> rcases onSide sb.symm w with ⟨q, hq⟩ | ⟨q, hq⟩
  all_goals rw [← hp, ← hq] at shorter ⊢
  · exact chordsCross_of_exchange_shorter_from_corner ij ik kj.symm x y p q shorter
  · exact chordsCross_of_exchange_shorter_on_common_side ij ik kj x y p q shorter
  · exact (chordsCross_of_exchange_shorter_on_common_side ij ik kj y x q p
      (by simpa only [add_comm] using shorter)).symm
  · have cross := chordsCross_of_exchange_shorter_from_corner ij.symm kj.symm ik
      (DirectedSide.reversePosition x) (DirectedSide.reversePosition y)
      (DirectedSide.reversePosition p) (DirectedSide.reversePosition q)
    have changed := cross (by simpa only [DirectedSide.between_point_reversePosition] using shorter)
    simpa only [DirectedSide.between_point_reversePosition] using changed

/-- At a shared first endpoint, re-pairing two chords cancels the
velocities of the far endpoints in the first variation. The two near
points move along the same oriented edge. -/
theorem hasDerivAt_chord_exchange {s a b : DirectedSide} (sa : s.side ≠ a.side) (sb : s.side ≠ b.side)
    {x y u w : ℝ → ℝ} {r dx dy du dw : ℝ}
    (hx : HasDerivAt x dx r) (hy : HasDerivAt y dy r) (hu : HasDerivAt u du r)
    (hw : HasDerivAt w dw r) (contact : x r = y r) :
    HasDerivAt (fun t =>
      (chordLengthAtArclength s a (x t, u t) + chordLengthAtArclength s b (y t, w t)) -
        (chordLengthAtArclength s a (y t, u t) + chordLengthAtArclength s b (x t, w t)))
      ((dx - dy) *
        (deriv (fun z => chordLengthAtArclength s a (z, u r)) (x r) -
          deriv (fun z => chordLengthAtArclength s b (z, w r)) (x r))) r := by
  let F := chordLengthAtArclength s a
  let G := chordLengthAtArclength s b
  let L := fderiv ℝ F (x r, u r)
  let N := fderiv ℝ G (x r, w r)
  have diffF : HasFDerivAt F L (x r, u r) := (differentiableAt_chordLengthAtArclength sa _).hasFDerivAt
  have diffG : HasFDerivAt G N (x r, w r) := (differentiableAt_chordLengthAtArclength sb _).hasFDerivAt
  have first := diffF.comp_hasDerivAt r (hx.prodMk hu)
  have second := diffG.comp_hasDerivAt_of_eq r (hy.prodMk hw) (Prod.ext contact rfl)
  have replaceF := diffF.comp_hasDerivAt_of_eq r (hy.prodMk hu) (Prod.ext contact rfl)
  have replaceG := diffG.comp_hasDerivAt r (hx.prodMk hw)
  have alongF := diffF.comp_hasDerivAt (x r) ((hasDerivAt_id (x r)).prodMk (hasDerivAt_const (x r) (u r)))
  have alongG := diffG.comp_hasDerivAt (x r) ((hasDerivAt_id (x r)).prodMk (hasDerivAt_const (x r) (w r)))
  have dF : deriv (fun z => F (z, u r)) (x r) = L (1, 0) := alongF.deriv
  have dG : deriv (fun z => G (z, w r)) (x r) = N (1, 0) := alongG.deriv
  change HasDerivAt (fun t => (F (x t, u t) + G (y t, w t)) - (F (y t, u t) + G (x t, w t)))
    ((dx - dy) * (deriv (fun z => F (z, u r)) (x r) - deriv (fun z => G (z, w r)) (x r))) r
  have derivative_sub (D : (ℝ × ℝ) →L[ℝ] ℝ) (far : ℝ) :
      D (dx, far) - D (dy, far) = (dx - dy) * D (1, 0) := by
    rw [← map_sub]
    have pair : ((dx, far) : ℝ × ℝ) - (dy, far) = (dx - dy) • ((1, 0) : ℝ × ℝ) := by
      ext <;> simp
    rw [pair, map_smul, smul_eq_mul]
  convert ((first.add second).sub (replaceF.add replaceG)) using 1
  · rfl
  · rw [dF, dG]
    linarith only [derivative_sub L du, derivative_sub N dw, mul_sub (dx - dy) (L (1, 0)) (N (1, 0))]

/-- A positive first-order saving dominates a stationary length cost
on the positive side of the perturbation parameter. -/
theorem eventually_linear_saving_gt_stationary_cost
    {saving cost : ℝ → ℝ} {r σ bound : ℝ}
    (save : HasDerivAt saving σ r) (stationary : HasDerivAt cost 0 r)
    (vanishes : saving r = 0) (smaller : bound < σ) :
    ∀ᶠ t in 𝓝[Set.Ioi r] r, (cost t - cost r) + bound * (t - r) < saving t := by
  let net (t : ℝ) := saving t - (cost t - cost r)
  have diff : HasDerivAt net σ r := by
    change HasDerivAt (saving - fun t => cost t - cost r) σ r
    simpa only [sub_zero] using save.sub (stationary.sub_const (cost r))
  have zero : net r = 0 := by simp [net, vanishes]
  have slopes := (hasDerivAt_iff_tendsto_slope.mp diff).eventually (eventually_gt_nhds smaller)
  have right : 𝓝[Set.Ioi r] r ≤ 𝓝[≠] r :=
    nhdsWithin_mono _ fun _ ht => by
      exact (show r < _ from ht).ne'
  filter_upwards [right slopes, self_mem_nhdsWithin] with t above later
  have positive : 0 < t - r := sub_pos.mpr later
  rw [slope_def_field, zero, sub_zero] at above
  have estimate := (lt_div_iff₀ positive).mp above
  dsimp only [net] at estimate
  linarith only [estimate]

end

end WellNestedWordProblem.Geometry.NormalPattern.IdealTriangle

#print axioms WellNestedWordProblem.Geometry.NormalPattern.IdealTriangle.differentiableAt_chordLengthAtArclength
#print axioms WellNestedWordProblem.Geometry.NormalPattern.IdealTriangle.chord_derivatives_ne_of_distinct_far_endpoints
#print axioms WellNestedWordProblem.Geometry.NormalPattern.IdealTriangle.hasDerivAt_chord_exchange
#print axioms WellNestedWordProblem.Geometry.NormalPattern.IdealTriangle.eventually_linear_saving_gt_stationary_cost
#print axioms WellNestedWordProblem.Geometry.NormalPattern.IdealTriangle.chordsCross_of_exchange_shorter
