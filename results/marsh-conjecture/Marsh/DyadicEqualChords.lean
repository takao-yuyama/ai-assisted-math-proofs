import Marsh.EqualChordMass
import Marsh.WeightedClock

/-!
# Vanishing mass for the explicit graded dyadic perturbations

The blocks and knots used here are those of the weighted clock estimate.
The wave is the distance to the actual finite set of knots.
-/

namespace Marsh.DyadicEqualChords

open Finset Set Filter
open scoped Topology BigOperators
open EqualChordMass WeightedClock.Dyadic

noncomputable def cell (n j k : ℕ) : ℝ × ℝ := (knot n j k, knot n j (k+1))

noncomputable def blockCells (n j : ℕ) : Finset (ℝ × ℝ) :=
  (Finset.range (cells n j)).image (cell n j)

noncomputable def allCells (n : ℕ) : Finset (ℝ × ℝ) :=
  (Finset.range n).biUnion (blockCells n)

theorem cell_width (n j k : ℕ) : (cell n j k).2 - (cell n j k).1 = width n j := by
  simp [cell,knot_succ]

private theorem knot_mono (n j : ℕ) : Monotone (knot n j) := by
  intro k k' h
  unfold knot
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (width_nonneg ..))

/-- Consecutive knots of any full tooth enclose no other global zero,
including at a boundary between two large blocks. -/
theorem cell_gap {n j k : ℕ} (hn : 0 < n) (hj : j < n) (hk : k < cells n j) :
    ∀ z ∈ zerosUpTo n n, z ≤ knot n j k ∨ knot n j (k+1) ≤ z := by
  have hEnd (i t : ℕ) (ht : t ≤ cells n i) : knot n i t ≤ blockStart n (i+1) :=
    ((knot_mono n i) ht).trans_eq (knot_last hn i)
  intro z hz
  rcases mem_insert.mp hz with rfl | hz
  · exact Or.inr ((hEnd j (k+1) hk).trans (blockStart_mono n hj))
  obtain ⟨i,_,hz⟩ := mem_biUnion.mp hz
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hz
  have ht' := (mem_range.mp ht).le
  rcases lt_trichotomy i j with before | rfl | after
  · exact Or.inl ((hEnd i t ht').trans ((blockStart_mono n before).trans (knot_ge ..)))
  · rcases le_or_gt t k with h | h
    · exact Or.inl (knot_mono n i h)
    · exact Or.inr (knot_mono n i h)
  · exact Or.inr ((hEnd j (k+1) hk).trans ((blockStart_mono n after).trans (knot_ge ..)))

/-- The concrete dyadic distance wave in the triangular-mesh interface. -/
noncomputable def mesh (n : ℕ) (hn : 0 < n) : TentMesh 1 where
  cells := allCells n
  wave := height n
  contains := by
    intro x hx
    obtain ⟨j,hj,hl,hr⟩ := adjacent_values (blockStart n) hn (x := x)
      (by simpa using hx.1) (by simpa [blockStart_self hn] using hx.2)
    obtain ⟨k,hk,hl',hr'⟩ := adjacent_values (knot n j) (cells_pos n j)
      (by simpa using hl) (by simpa [knot_last hn] using hr)
    exact ⟨cell n j k,mem_biUnion.mpr ⟨j,mem_range.mpr hj,mem_image_of_mem _ (mem_range.mpr hk)⟩,hl',hr'⟩
  tent := by
    intro J hJ x hx
    obtain ⟨j,hj,hJ⟩ := mem_biUnion.mp hJ
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hJ
    have hj' := mem_range.mp hj
    have hk' := mem_range.mp hk
    exact WeightedClock.Teeth.infDist_on_gap _ (knot_mem hn hj' hk'.le) (knot_mem hn hj' hk') hx
      (cell_gap hn hj' hk')

theorem weak_large_cells (n : ℕ) (hn : 0 < n) {s : ℝ} (hs : 0 ≤ s) :
    s*((mesh n hn).large s).card ≤ 2/n := by
  let J := (Finset.range n).filter (fun j => s ≤ width n j)
  have sub : (mesh n hn).large s ⊆ J.biUnion (blockCells n) := by
    intro I hI
    obtain ⟨hI,hw⟩ := mem_filter.mp hI
    obtain ⟨j,hj,hb⟩ := mem_biUnion.mp hI
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hb
    rw [cell_width] at hw
    exact mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨hj,hw⟩,mem_image_of_mem _ hk⟩
  have count : ((mesh n hn).large s).card ≤ ∑ j ∈ J, cells n j :=
    (Finset.card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum fun j _ =>
      (card_image_le (s := Finset.range (cells n j)) (f := cell n j)).trans (card_range _).le))
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr count) hs).trans (weak_width_count hn s)

/-- The variable-curve equal-chord lemma on the actual dyadic grids.
Uniform Lipschitz control of the perturbations, their weak cell bound, and
the three possible limiting transverse velocity fields are all discharged. -/
theorem approximate_equal_chords_along {r : ℝ → ℝ} (pieces : AffinePieces 1 r) {U V L : ℝ}
    (hU : 0 ≤ U) (hV : 0 ≤ V) (hL : 0 ≤ L) (positive : ∀ x ∈ Set.Icc 0 1, 1 ≤ r x)
    (radBound : ∀ x ∈ Set.Icc 0 1, |r x| ≤ U)
    (radLip : ∀ a ∈ Set.Icc 0 1, ∀ b ∈ Set.Icc 0 1, a ≤ b → |r b-r a| ≤ V*(b-a))
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (A : ℕ → Packing 1) (v : ℕ → ℝ × ℝ) (e : ℕ → ℝ)
    (hv : Tendsto v atTop (𝓝 0)) (hn : ∀ n, v n ≠ 0)
    (he : Tendsto e atTop (𝓝 0)) (he₀ : ∀ n, 0 ≤ e n) (he' : ∀ n, e n ≤ 1/2)
    (hshort : ∀ n I, I ∈ (A n).tiles → I.2-I.1 ≤ 1/2)
    (hch : ∀ n I, I ∈ (A n).tiles →
      ‖(radial (2*Real.pi) (fun t => r t+L*height (N n+1) t) I.2 -
          radial (2*Real.pi) (fun t => r t+L*height (N n+1) t) I.1)-v n‖ ≤ e n*‖v n‖) :
    Tendsto (fun n => (A n).mass) atTop (𝓝 0) := by
  let Z n := mesh (N n+1) (Nat.succ_pos _)
  let W n := (2:ℝ)/(N n+1 : ℕ)
  have hW : Tendsto W atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (2:ℝ)).comp ((tendsto_add_atTop_nat 1).comp hN)
  have hW₀ (n) : 0 < W n := by dsimp [W]; positivity
  have weak (n s) (hs : 0 < s) : s*((Z n).large s).card ≤ W n :=
    weak_large_cells (N n+1) (Nat.succ_pos _) hs.le
  obtain ⟨K,hK,lip⟩ := uniform_tent_chord_upper (ω := 2*Real.pi) hL hU hV radBound radLip Z W hW
    (fun n => (hW₀ n).le) weak
  apply tent_packing pieces (by positivity : 0 < 2*Real.pi) hK hL positive Z W hW hW₀ weak
    A v e hv hn he he₀ he' _ _ hch
  · intro n I hi
    nlinarith only [mul_le_mul_of_nonneg_left (hshort n I hi) Real.pi_pos.le]
  · intro n I hi
    have hl := ((A n).positive I hi).le
    have hw := (A n).within I hi
    exact lip n _ ⟨hw.1,hl.trans hw.2⟩ _ ⟨hw.1.trans hl,hw.2⟩ hl

/-- A radius on a lift of the parameter circle to `[0,2]`.
Periodic endpoint compatibility is used when identifying this function
with a continuous function on the circle, but is unnecessary for packing. -/
noncomputable def liftRadius (r : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x ≤ 1 then r x else r (x-1)

/-- The microscopic estimate for arcs that may cross the circle seam:
represent each by its start in `[0,1]` and its unwrapped end in `[0,2]`.
All crossing arcs meet the single marked point 1. -/
theorem approximate_circle_chords_along {r : ℝ → ℝ} (pieces : AffinePieces 1 r) {U V L : ℝ}
    (hU : 0 ≤ U) (hV : 0 ≤ V) (hL : 0 ≤ L) (positive : ∀ x ∈ Set.Icc 0 1, 1 ≤ r x)
    (radBound : ∀ x ∈ Set.Icc 0 1, |r x| ≤ U)
    (radLip : ∀ a ∈ Set.Icc 0 1, ∀ b ∈ Set.Icc 0 1, a ≤ b → |r b-r a| ≤ V*(b-a))
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (A : ℕ → Packing 2) (v : ℕ → ℝ × ℝ) (e : ℕ → ℝ)
    (hv : Tendsto v atTop (𝓝 0)) (hn : ∀ n, v n ≠ 0)
    (he : Tendsto e atTop (𝓝 0)) (he₀ : ∀ n, 0 ≤ e n) (he' : ∀ n, e n ≤ 1/2)
    (hstart : ∀ n I, I ∈ (A n).tiles → I.1 ≤ 1)
    (hshort : ∀ n I, I ∈ (A n).tiles → I.2-I.1 ≤ 1/2)
    (hch : ∀ n I, I ∈ (A n).tiles →
      ‖(radial (2*Real.pi) (liftRadius (fun t => r t+L*height (N n+1) t)) I.2 -
          radial (2*Real.pi) (liftRadius (fun t => r t+L*height (N n+1) t)) I.1)-v n‖ ≤ e n*‖v n‖) :
    Tendsto (fun n => (A n).mass) atTop (𝓝 0) := by
  let keep (I : ℝ × ℝ) := I.2 ≤ 1
  let G n := (A n).select keep
  let H n := (A n).select fun I => ¬keep I
  let A₁ (n) : Packing 1 := {
    tiles := (G n).tiles
    positive := (G n).positive
    within := fun I hi => ⟨((G n).within I hi).1,(Packing.mem_select.mp hi).2⟩
    disjoint := (G n).disjoint
  }
  have good : Tendsto (fun n => (G n).mass) atTop (𝓝 0) := by
    apply approximate_equal_chords_along pieces hU hV hL positive radBound radLip N hN A₁ v e hv hn he he₀ he'
      (fun n I hi => hshort n I (Packing.mem_select.mp hi).1)
    intro n I hi
    have hm := (A₁ n).within I hi
    have hI := (Packing.mem_select.mp hi).1
    simpa [radial,liftRadius,hm.2,hstart n I hI] using hch n I hI
  have badBound n : (H n).mass ≤ 2*‖v n‖ := by
    have pos (t) (ht : t ∈ Set.Icc (0:ℝ) 2) :
        1 ≤ liftRadius (fun t => r t+L*height (N n+1) t) t := by
      let f x := r x + L*height (N n+1) x
      have h (x) (hx : x ∈ Set.Icc 0 1) : 1 ≤ f x :=
        (positive _ hx).trans (le_add_of_nonneg_right (mul_nonneg hL (height_nonneg ..)))
      by_cases h' : t ≤ 1
      · simpa [liftRadius,h',f] using h t ⟨ht.1,h'⟩
      · simpa [liftRadius,h',f] using h (t-1) ⟨by linarith,by linarith [ht.2]⟩
    have bound (I : ℝ × ℝ) (hi : I ∈ (H n).tiles) : I.2-I.1 ≤ ‖v n‖ := by
      have hI := (Packing.mem_select.mp hi).1
      have hpos := (A n).positive I hI
      have hw := (A n).within I hI
      have ha := pos I.1 ⟨hw.1,hpos.le.trans hw.2⟩
      have hb := pos I.2 ⟨hw.1.trans hpos.le,hw.2⟩
      have hr := radial_chord_lower (by positivity : 0 < 2*Real.pi) hpos.le
        (by nlinarith only [mul_le_mul_of_nonneg_left (hshort n I hI) Real.pi_pos.le]) ha hb
      let z := radial (2*Real.pi) (liftRadius (fun t => r t+L*height (N n+1) t)) I.2 -
        radial (2*Real.pi) (liftRadius (fun t => r t+L*height (N n+1) t)) I.1
      change (2*Real.pi/Real.pi)*(I.2-I.1) ≤ ‖z‖ at hr
      have hz : ‖z‖ ≤ ‖z-v n‖+‖v n‖ := by simpa using norm_add_le (z-v n) (v n)
      have happrox : ‖z-v n‖ ≤ (1/2)*‖v n‖ :=
        (hch n I hI).trans (mul_le_mul_of_nonneg_right (he' n) (norm_nonneg _))
      rw [mul_div_cancel_right₀ (2:ℝ) Real.pi_ne_zero] at hr
      linarith [norm_nonneg (v n)]
    have hit (I : ℝ × ℝ) (hi : I ∈ (H n).tiles) : ∃ z ∈ ({1} : Finset ℝ), z ∈ Set.Icc I.1 I.2 := by
      obtain ⟨hI,hr⟩ := Packing.mem_select.mp hi
      exact ⟨1,by simp,hstart n I hI,(lt_of_not_ge hr).le⟩
    simpa using (H n).mass_hit_bound {1} (norm_nonneg (v n)) bound hit
  have bad : Tendsto (fun n => (H n).mass) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa using hv.norm.const_mul 2)
      (fun n => (H n).mass_nonneg) badBound
  simpa only [G,H,Packing.mass_select_add,add_zero] using good.add bad

noncomputable def wrap (t : ℝ) : ℝ := if t ≤ 1 then t else t-1

theorem wrap_mem {t : ℝ} (h : t ∈ Set.Icc 0 2) : wrap t ∈ Set.Icc 0 1 := by
  by_cases ht : t ≤ 1
  · simpa [wrap,ht] using And.intro h.1 ht
  · simp only [wrap,ite_eq_right ht,Set.mem_Icc]
    constructor <;> linarith [h.2]

theorem lift_eq (r : ℝ → ℝ) (t : ℝ) : liftRadius r t = r (wrap t) := by
  by_cases ht : t ≤ 1 <;> simp [liftRadius,wrap,ht]

/-- Splitting once at the common periodic boundary preserves a scalar
Lipschitz bound on the doubled interval. -/
theorem lift_lip {f : ℝ → ℝ} {K a b : ℝ} (ends : f 1 = f 0)
    (lip : ∀ x ∈ Set.Icc 0 1, ∀ y ∈ Set.Icc 0 1, x ≤ y → |f y-f x| ≤ K*(y-x))
    (ha : a ∈ Set.Icc 0 2) (hb : b ∈ Set.Icc 0 2) (hab : a ≤ b) :
    |liftRadius f b-liftRadius f a| ≤ K*(b-a) := by
  by_cases hb' : b ≤ 1
  · simpa [liftRadius,hb',hab.trans hb'] using lip a ⟨ha.1,hab.trans hb'⟩ b ⟨hb.1,hb'⟩ hab
  by_cases ha' : a ≤ 1
  · have left := lip a ⟨ha.1,ha'⟩ 1 ⟨zero_le_one,le_rfl⟩ ha'
    have right := lip 0 ⟨le_rfl,zero_le_one⟩ (b-1) ⟨by linarith,by linarith [hb.2]⟩ (by linarith)
    have eq : f (b-1)-f a = (f (b-1)-f 0)+(f 1-f a) := by rw [ends]; ring
    simp only [liftRadius,ite_eq_left ha',ite_eq_right hb']
    rw [eq]
    refine (abs_add_le ..).trans ?_
    linarith
  · have bound := lip (a-1) ⟨by linarith,by linarith [ha.2]⟩
      (b-1) ⟨by linarith,by linarith [hb.2]⟩ (by linarith)
    simpa [liftRadius,ha',hb'] using bound

/-- The actual curves on the doubled parameter domain. Mesh index zero
denotes the first positive grid. -/
noncomputable def perturbed (r : ℝ → ℝ) (L : ℝ) (n : ℕ) :=
  radial (2*Real.pi) (liftRadius (fun t => r t+L*height (n+1) t))

noncomputable def background (r : ℝ → ℝ) := radial (2*Real.pi) (liftRadius r)

theorem height_small (n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc 0 1) : height (n+1) x ≤ 2/(n+1 : ℕ) :=
  (mesh (n+1) (Nat.succ_pos _)).wave_le_of_weak (by positivity)
    (fun s hs => weak_large_cells _ (Nat.succ_pos n) hs.le) hx

private theorem height_ends (n : ℕ) : height (n+1) 1 = height (n+1) 0 := by
  have h0 : (0:ℝ) ∈ zerosUpTo (n+1) (n+1) := by
    simpa using (blockStart_mem (n := n+1) (Nat.zero_le (n+1)))
  have h1 : (1:ℝ) ∈ zerosUpTo (n+1) (n+1) := by
    simpa [blockStart_self (Nat.succ_pos n)] using (blockStart_mem (n := n+1) (le_refl (n+1)))
  exact (Metric.infDist_zero_of_mem (show 1 ∈ (zerosUpTo (n+1) (n+1) : Set ℝ) from h1)).trans
    (Metric.infDist_zero_of_mem (show 0 ∈ (zerosUpTo (n+1) (n+1) : Set ℝ) from h0)).symm

theorem lifted_uniform_lip {r : ℝ → ℝ} {U V L : ℝ}
    (hU : 0 ≤ U) (hV : 0 ≤ V) (hL : 0 ≤ L) (endEq : r 1 = r 0)
    (radBound : ∀ x ∈ Set.Icc 0 1, |r x| ≤ U)
    (radLip : ∀ a ∈ Set.Icc 0 1, ∀ b ∈ Set.Icc 0 1, a ≤ b → |r b-r a| ≤ V*(b-a)) :
    ∃ K ≥ 0, ∀ n a, a ∈ Set.Icc 0 2 → ∀ b, b ∈ Set.Icc 0 2 → a ≤ b →
      ‖perturbed r L n b - perturbed r L n a‖ ≤ K*(b-a) := by
  refine ⟨(V+L)+(U+L*2)*|2*Real.pi|,by positivity,?_⟩
  intro n a ha b hb hab
  let f t := r t + L*height (n+1) t
  have h (t) (ht : t ∈ Set.Icc 0 1) : |f t| ≤ U+L*2 := by
    have hs : (2:ℝ)/(n+1 : ℕ) ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]
      push_cast
      nlinarith [show (0:ℝ) ≤ n from Nat.cast_nonneg n]
    apply (abs_add_le ..).trans (add_le_add (radBound t ht) ?_)
    rw [abs_mul,abs_of_nonneg hL,abs_of_nonneg (height_nonneg ..)]
    exact mul_le_mul_of_nonneg_left ((height_small n ht).trans hs) hL
  have hlip (x) (hx : x ∈ Set.Icc 0 1) (y) (hy : y ∈ Set.Icc 0 1) (hxy : x ≤ y) :
      |f y-f x| ≤ (V+L)*(y-x) := by
    have eq : f y-f x = (r y-r x)+L*(height (n+1) y-height (n+1) x) := by dsimp [f]; ring
    rw [eq,add_mul]
    refine (abs_add_le ..).trans (add_le_add (radLip _ hx _ hy hxy) ?_)
    rw [abs_mul,abs_of_nonneg hL]
    have hh := height_lipschitz (n+1) y x
    rw [abs_of_nonneg (sub_nonneg.mpr hxy)] at hh
    exact mul_le_mul_of_nonneg_left hh hL
  apply radial_chord_upper (r := liftRadius f) hab
  · rw [lift_eq]; exact h _ (wrap_mem ha)
  · apply lift_lip _ hlip ha hb hab
    simp [f,endEq,height_ends]

/-- The displacement error of the perturbed point is uniform, including
parameters on the other side of the seam. -/
theorem perturbed_error {r : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L) (n : ℕ) {t : ℝ}
    (ht : t ∈ Set.Icc 0 2) :
    ‖perturbed r L n t - background r t‖ ≤ L*(2/(n+1 : ℕ)) := by
  let H := L*height (n+1) (wrap t)
  have hH : 0 ≤ H := mul_nonneg hL (height_nonneg ..)
  have hb : H ≤ L*(2/(n+1 : ℕ)) := mul_le_mul_of_nonneg_left (height_small n (wrap_mem ht)) hL
  have eq : perturbed r L n t - background r t =
      (H*Real.cos (2*Real.pi*t),H*Real.sin (2*Real.pi*t)) := by
    ext <;> simp [perturbed,background,radial,lift_eq,H] <;> ring
  rw [eq]
  change max |H*Real.cos _| |H*Real.sin _| ≤ _
  rw [abs_mul H _,abs_mul H _,abs_of_nonneg hH]
  apply (max_le ?_ ?_).trans hb
  · simpa using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (2*Real.pi*t)) hH
  · simpa using mul_le_mul_of_nonneg_left (Real.abs_sin_le_one (2*Real.pi*t)) hH

end Marsh.DyadicEqualChords
