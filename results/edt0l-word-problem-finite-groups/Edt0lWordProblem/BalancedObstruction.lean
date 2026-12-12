import Edt0lWordProblem.IntervalStates
import Edt0lWordProblem.NowhereDense
import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# No continuous balanced sweep of finite unions of intervals

Around each spatial point choose a rational window in which the state is
an initial or final segment. Finitely many such windows cover the unit
interval. There are countably many finite covers, so one cover works on
a dense set of times in some open interval. Its endpoints, computed from
the local volumes, are continuous even at the other times. This avoids
having to select a continuous global ordering of possibly empty components.
-/

namespace Edt0lWordProblem

open Set Filter MeasureTheory
open scoped Topology ENNReal symmDiff

namespace WindowArgument

abbrev Window := ℚ × ℚ × Bool

def window (w : Window) : Set ℝ := Ioc (w.1 : ℝ) (w.2.1 : ℝ)

noncomputable def endpoint (w : Window) (S : Set ℝ) : ℝ :=
  if w.2.2 then w.1 + volume.real (S ∩ window w)
  else w.2.1 - volume.real (S ∩ window w)

def Fits (S : Set ℝ) (w : Window) : Prop :=
  ∀ z ∈ window w, (z ∈ S ↔ if w.2.2 then z ≤ endpoint w S else ¬ z ≤ endpoint w S)

private theorem prefix_fits {S : Set ℝ} {a b : ℚ} {x : ℝ}
    (hx : x ∈ Icc (a : ℝ) b) (h : S ∩ Ioc (a : ℝ) b = Ioc (a : ℝ) x) :
    Fits S (a,b,true) := by
  intro z hz
  change z ∈ Ioc (a : ℝ) b at hz
  have e : endpoint (a,b,true) S = x := by
    simp only [endpoint, window, ite_true, h, Real.volume_real_Ioc_of_le hx.1]
    ring
  rw [e]
  change z ∈ S ↔ z ≤ x
  have m : z ∈ S ∩ Ioc (a : ℝ) b ↔ z ∈ Ioc (a : ℝ) x := by rw [h]
  simpa only [mem_inter_iff, hz, and_true, mem_Ioc, hz.1, true_and] using m

private theorem suffix_fits {S : Set ℝ} {a b : ℚ} {x : ℝ}
    (hx : x ∈ Icc (a : ℝ) b) (h : S ∩ Ioc (a : ℝ) b = Ioc x b) :
    Fits S (a,b,false) := by
  intro z hz
  change z ∈ Ioc (a : ℝ) b at hz
  have e : endpoint (a,b,false) S = x := by
    simp only [endpoint, window, Bool.false_eq_true, ite_false, h, Real.volume_real_Ioc_of_le hx.2]
    ring
  rw [e]
  change z ∈ S ↔ ¬z ≤ x
  have m : z ∈ S ∩ Ioc (a : ℝ) b ↔ z ∈ Ioc x b := by rw [h]
  simpa only [mem_inter_iff, hz, and_true, mem_Ioc, hz.2, not_le] using m

private theorem fits_of_two_sides {S : Set ℝ} {a b : ℚ} {x : ℝ}
    (hx : x ∈ Ioo (a : ℝ) b)
    (left : ∀ z ∈ Ioc (a : ℝ) x, z ∈ S ↔ x ∈ S)
    (right : ∀ z ∈ Ioc x (b : ℝ), z ∈ S ↔ (b : ℝ) ∈ S) :
    ∃ side, Fits S (a,b,side) := by
  have hx' : x ∈ Icc (a : ℝ) b := Ioo_subset_Icc_self hx
  have hab := hx.1.le.trans hx.2.le
  by_cases hl : x ∈ S
  · by_cases hr : (b : ℝ) ∈ S
    · refine ⟨true, prefix_fits (x := b) ⟨hab, le_rfl⟩ ?_⟩
      ext z
      specialize left z
      specialize right z
      simp only [mem_inter_iff, mem_Ioc] at left right ⊢
      grind
    · refine ⟨true, prefix_fits hx' ?_⟩
      ext z
      specialize left z
      specialize right z
      simp only [mem_inter_iff, mem_Ioc] at left right ⊢
      grind
  · by_cases hr : (b : ℝ) ∈ S
    · refine ⟨false, suffix_fits hx' ?_⟩
      ext z
      specialize left z
      specialize right z
      simp only [mem_inter_iff, mem_Ioc] at left right ⊢
      grind
    · refine ⟨true, prefix_fits (x := a) ⟨le_rfl, hab⟩ ?_⟩
      ext z
      specialize left z
      specialize right z
      simp only [mem_inter_iff, mem_Ioc] at left right ⊢
      grind

private theorem exists_window {S : Set ℝ} {r : ℕ} (hs : IntervalState r S) (x : ℝ) :
    ∃ w : Window, x ∈ Ioo (w.1 : ℝ) w.2.1 ∧ Fits S w := by
  classical
  obtain ⟨l, _, _, _, rfl⟩ := hs
  let E : Set ℝ := (Prod.fst '' {e | e ∈ l}) ∪ (Prod.snd '' {e | e ∈ l})
  have hfin : E.Finite :=
    ((List.finite_toSet l).image _).union ((List.finite_toSet l).image _)
  obtain ⟨u, v, hx, hfree⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    ((hfin.sdiff (t := {x})).isClosed.isOpen_compl.mem_nhds (show x ∈ (E \ {x})ᶜ by simp))
  obtain ⟨a, hua, hax⟩ := exists_rat_btwn hx.1
  obtain ⟨b, hxb, hbv⟩ := exists_rat_btwn hx.2
  have hchoice (p : ℝ) (hp : p ∈ E) : p ≤ u ∨ p = x ∨ v ≤ p := by
    by_contra! h
    exact hfree (show p ∈ Ioo u v from ⟨h.1, h.2.2⟩) ⟨hp, h.2.1⟩
  have he (p q : ℝ) (hu : u < p) (hv : p < v) (hu' : u < q) (hv' : q < v)
      (hside : p ≤ x ↔ q ≤ x) :
      p ∈ (⋃ e ∈ l, Ioc e.1 e.2) ↔ q ∈ (⋃ e ∈ l, Ioc e.1 e.2) := by
    simp only [mem_iUnion, mem_Ioc, exists_prop]
    apply exists_congr
    intro e
    apply and_congr_right
    intro he
    have h₁ := hchoice e.1 (Or.inl ⟨e, he, rfl⟩)
    have h₂ := hchoice e.2 (Or.inr ⟨e, he, rfl⟩)
    grind
  have hax' : x ∈ Ioo (a : ℝ) b := ⟨hax,hxb⟩
  obtain ⟨c, hc⟩ := fits_of_two_sides (S := ⋃ e ∈ l, Ioc e.1 e.2) hax'
    (fun z hz => he z x (hua.trans hz.1) (hz.2.trans_lt hx.2) hx.1 hx.2 (iff_of_true hz.2 le_rfl))
    (fun z hz => he z b (hx.1.trans hz.1) (hz.2.trans_lt hbv) (hx.1.trans hxb) hbv
      (iff_of_false (not_le.mpr hz.1) (not_le.mpr hxb)))
  exact ⟨(a,b,c), hax', hc⟩

private def Good (S : Set ℝ) (C : Finset Window) : Prop :=
  (∀ z ∈ Icc (0 : ℝ) 1, ∃ w ∈ C, z ∈ window w) ∧ ∀ w ∈ C, Fits S w

private theorem exists_good {S : Set ℝ} {r : ℕ} (hs : IntervalState r S) :
    ∃ C : Finset Window, Good S C := by
  classical
  choose W hw hfit using exists_window hs
  obtain ⟨s, hs⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).elim_finite_subcover
    (fun x => Ioo ((W x).1 : ℝ) (W x).2.1) (fun _ => isOpen_Ioo)
    (fun x _ => mem_iUnion.mpr ⟨x, hw x⟩)
  refine ⟨s.image W, ?_, ?_⟩
  · intro z hz
    obtain ⟨x, hx⟩ := mem_iUnion.mp (hs hz)
    obtain ⟨hxs, hzx⟩ := mem_iUnion.mp hx
    exact ⟨W x, Finset.mem_image_of_mem _ hxs, hzx.1, hzx.2.le⟩
  · intro w hw'
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hw'
    exact hfit x

private theorem window_continuous {r : ℕ} {states : ℝ → Set ℝ}
    (hs : ∀ t ∈ Icc (0 : ℝ) 1, IntervalState r (states t))
    (hd : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, volume.real (states s ∆ states t) ≤ |s-t|)
    (w : Window) : ContinuousOn (fun t => endpoint w (states t)) (Icc 0 1) := by
  have hsub (t) (ht : t ∈ Icc (0 : ℝ) 1) : states t ⊆ Ioc 0 1 := by
    obtain ⟨e, he, he'⟩ := (hs t ht).exists_endpoints
    rw [← he']
    exact IntervalState.region_subset he
  have hmeas (t) (ht : t ∈ Icc (0 : ℝ) 1) : MeasurableSet (states t ∩ window w) := by
    obtain ⟨e, _, he⟩ := (hs t ht).exists_endpoints
    rw [← he]
    exact (IntervalState.measurableSet_region e).inter measurableSet_Ioc
  have hfin : volume (Ioc (0 : ℝ) 1) ≠ ∞ := by simp
  have hvol : LipschitzOnWith 1 (fun t => volume.real (states t ∩ window w)) (Icc 0 1) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro s hst t htt
    simp only [Real.dist_eq, NNReal.coe_one, one_mul]
    refine (abs_measureReal_sub_le_measureReal_symmDiff'
      (hmeas s hst).nullMeasurableSet (hmeas t htt).nullMeasurableSet
      (measure_ne_top_of_subset (inter_subset_left.trans (hsub s hst)) hfin)
      (measure_ne_top_of_subset (inter_subset_left.trans (hsub t htt)) hfin)).trans ?_
    refine le_trans (measureReal_mono ?_ (measure_ne_top_of_subset ?_ hfin)) (hd s hst t htt)
    · intro z hz
      simp only [mem_symmDiff, mem_inter_iff] at hz ⊢
      tauto
    · intro z hz
      rcases mem_symmDiff.mp hz with h | h
      · exact hsub s hst h.1
      · exact hsub t htt h.1
  unfold endpoint
  split
  · exact continuousOn_const.add hvol.continuousOn
  · exact continuousOn_const.sub hvol.continuousOn

private theorem exists_dense_cover {r : ℕ} {states : ℝ → Set ℝ}
    (hs : ∀ t ∈ Icc (0 : ℝ) 1, IntervalState r (states t)) :
    ∃ (C : Finset Window) (a b : ℝ), a < b ∧ Ioo a b ⊆ Icc (0 : ℝ) 1 ∧
      ∀ c d : ℝ, c < d → Ioo c d ⊆ Ioo a b → ∃ t ∈ Ioo c d, Good (states t) C := by
  let U (C : Finset Window) := {t : ℝ | t ∈ Icc (0 : ℝ) 1 → Good (states t) C}
  have hcover : ⋃ C, closure (U C) = univ := by
    apply eq_univ_of_forall
    intro t
    apply mem_iUnion.mpr
    by_cases ht : t ∈ Icc (0 : ℝ) 1
    · obtain ⟨C, hc⟩ := exists_good (hs t ht)
      exact ⟨C, subset_closure (fun _ => hc : t ∈ U C)⟩
    · exact ⟨∅, subset_closure (fun h => (ht h).elim : t ∈ U ∅)⟩
  obtain ⟨x, hx, hx'⟩ := (dense_iUnion_interior_of_closed (fun _ => isClosed_closure)
    hcover).exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr (zero_lt_one : (0 : ℝ) < 1))
  obtain ⟨C, hc⟩ := mem_iUnion.mp hx
  obtain ⟨a,b,hab,h⟩ := mem_nhds_iff_exists_Ioo_subset.mp (inter_mem
    (mem_interior_iff_mem_nhds.mp hc) (isOpen_Ioo.mem_nhds hx'))
  have hi : Ioo a b ⊆ Icc (0 : ℝ) 1 :=
    (h.trans inter_subset_right).trans Ioo_subset_Icc_self
  refine ⟨C, a, b, hab.1.trans hab.2, hi, ?_⟩
  intro c d hcd hI
  obtain ⟨u, hu⟩ := nonempty_Ioo.mpr hcd
  obtain ⟨v, hv, hg⟩ := mem_closure_iff.mp (h (hI hu)).1 _ isOpen_Ioo hu
  exact ⟨v, hv, hg (hi (hI hv))⟩

end WindowArgument
open WindowArgument

/-- Continuous motion in symmetric-difference distance cannot increase the
mass of a closed nowhere dense subset at a strictly positive constant rate. -/
theorem not_balanced_flow {K : Set ℝ} (hK : IsClosed K) (hn : IsNowhereDense K)
    (hsub : K ⊆ Icc 0 1) (r : ℕ) (states : ℝ → Set ℝ)
    (hs : ∀ t ∈ Icc (0 : ℝ) 1, IntervalState r (states t))
    (hd : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, volume.real (states s ∆ states t) ≤ |s-t|)
    (hm : ∀ t ∈ Icc (0 : ℝ) 1, volume.real (states t ∩ K) = t/2) : False := by
  obtain ⟨C, a, b, hab, hi, dense⟩ := exists_dense_cover hs
  obtain ⟨c,d,hcd,hs',hconstant⟩ := exists_Ioo_forall_constant_below hK hn hab
    (fun w : C => fun t => endpoint w.val (states t))
    (fun w => (window_continuous hs hd w.val).mono hi)
  obtain ⟨z, hcz, hzd⟩ := exists_between hcd
  obtain ⟨x,hx,hgx⟩ := dense c z hcz ((Ioo_subset_Ioo_right hzd.le).trans hs')
  obtain ⟨y,hy,hgy⟩ := dense z d hzd ((Ioo_subset_Ioo_left hcz.le).trans hs')
  have hx' : x ∈ Ioo c d := ⟨hx.1, hx.2.trans hzd⟩
  have hy' : y ∈ Ioo c d := ⟨hcz.trans hy.1, hy.2⟩
  have he : states x ∩ K = states y ∩ K := by
    ext p
    by_cases hp : p ∈ K
    · obtain ⟨w,hw,hpw⟩ := hgx.1 p (hsub hp)
      have hle : p ≤ endpoint w (states x) ↔ p ≤ endpoint w (states y) := by
        have e := hconstant ⟨w,hw⟩ x hx' y hy'
        simpa only [mem_inter_iff, hp, true_and, mem_Iic] using Set.ext_iff.mp e p
      simp only [mem_inter_iff, hp, and_true, hgx.2 w hw p hpw, hgy.2 w hw p hpw, hle]
    · simp [hp]
  have hm' := hm x (hi (hs' hx'))
  rw [he, hm y (hi (hs' hy'))] at hm'
  linarith [hx.2,hy.1]

end Edt0lWordProblem
