import KanazawaSalvati.RankThree.ShortArcs

/-! Displacement lost on a circular arc when a parent omits part of the parameter interval.
Clamping to either linear piece of the arc reduces the estimate to a sum over the parent's gaps. -/

namespace WellNestedWordProblem.MCFG.FiniteRank

open WellNestedWordProblem.MCFG.RankThree Set BigOperators

variable {V : Type*} [NormedAddCommGroup V]

-- The missing displacement is the sum over the gaps. Peel off the first interval.
private theorem gap_bound {f : ℝ → V} {L : ℝ}
    (lip : ∀ x y, x ≤ y → ‖f y-f x‖ ≤ L*(y-x))
    {r : ℕ} (I : Fin r → Span) {a b : ℝ} (hab : a ≤ b)
    (lo : ∀ i, a ≤ (I i).1) (hi : ∀ i, (I i).2 ≤ b)
    (ord : ∀ i j, i < j → (I i).2 ≤ (I j).1) :
    ‖f b-f a-displacement f I‖ ≤ L*(b-a-mass I) := by
  induction r generalizing a with
  | zero => simpa [mass,displacement] using lip a b hab
  | succ n ih =>
    let J (i : Fin n) := I i.succ
    have tail := ih J (hi 0) (fun i => ord 0 _ (Fin.succ_pos i))
      (fun i => hi i.succ) (fun i j hij => ord _ _ (Fin.succ_lt_succ_iff.mpr hij))
    have head := lip _ _ (lo 0)
    rw [displacement,Fin.sum_univ_succ,mass,Fin.sum_univ_succ]
    change ‖f b-f a-((f (I 0).2-f (I 0).1)+displacement f J)‖ ≤
      L*(b-a-((I 0).length+mass J))
    rw [show f b-f a-((f (I 0).2-f (I 0).1)+displacement f J) =
      (f b-f (I 0).2-displacement f J)+(f (I 0).1-f a) by abel]
    refine (norm_add_le _ _).trans ((add_le_add tail head).trans_eq ?_)
    unfold Span.length; ring

-- Clamp both endpoints into the test interval. Empty intersections can be based
-- at either endpoint because their displacement is zero.
private def clamp (q : Span) (x : ℝ) := max q.1 (min x q.2)

private theorem clamp_clip (f : ℝ → V) (p q : Span) (hp : p.Valid) (hq : q.Valid) :
    f (clamp q p.2)-f (clamp q p.1) = f (p.clip q).2 - f (p.clip q).1 := by
  rcases p with ⟨u,v⟩; rcases q with ⟨a,b⟩
  change u ≤ v at hp
  change a ≤ b at hq
  simp only [clamp,Span.clip]
  grind

private theorem gap_on_span {f : ℝ → V} {L : ℝ} (hL : 0 ≤ L)
    (lip : ∀ x y, x ∈ Icc (0:ℝ) 7 → y ∈ Icc (0:ℝ) 7 → ‖f y-f x‖ ≤ L*|y-x|)
    {r : ℕ} (p : Layout 7 r) (q : Span) (hlo : 0 ≤ q.1) (hq : q.Valid) (hhi : q.2 ≤ 7) :
    ‖f q.2-f q.1-displacement f (fun i => (p.spans i).clip q)‖ ≤ L*(7-mass p.spans) := by
  let g (x : ℝ) := f (clamp q x)
  have range (x : ℝ) : clamp q x ∈ Icc 0 7 :=
    ⟨hlo.trans (le_max_left _ _),max_le (hq.trans hhi) ((min_le_right _ _).trans hhi)⟩
  have limit (x y : ℝ) (hxy : x ≤ y) : ‖g y-g x‖ ≤ L*(y-x) := by
    apply (lip _ _ (range _) (range _)).trans
    apply mul_le_mul_of_nonneg_left _ hL
    have hh := (abs_max_sub_max_le_abs (min y q.2) (min x q.2) q.1)
    rw [← abs_of_nonneg (sub_nonneg.mpr hxy)]
    unfold clamp
    rw [max_comm q.1,max_comm q.1]
    exact hh.trans (by simpa using abs_min_sub_min_le_max y q.2 x q.2)
  have h := gap_bound limit p.spans (by norm_num : (0:ℝ) ≤ 7) p.lower p.upper
    (fun _ _ => p.order)
  have hg : displacement g p.spans = displacement f (fun i => (p.spans i).clip q) :=
    Finset.sum_congr rfl (fun i _ => clamp_clip f _ _ (p.valid_span i) hq)
  change ‖g 7-g 0-displacement g p.spans‖ ≤ L*(7-0-mass p.spans) at h
  rw [hg] at h
  simpa only [sub_zero,g,clamp,min_eq_right hhi,min_eq_left (hlo.trans hq),max_eq_right hq,
    max_eq_left hlo] using h

theorem arc_span_bounds (a : CircularArc) (i : Fin 2) :
    0 ≤ (a.spans i).1 ∧ (a.spans i).2 ≤ 7 := by
  rcases a with ⟨b,p⟩
  have hv := p.valid_span 0
  change (p.spans 0).1 ≤ (p.spans 0).2 at hv
  have hl := p.lower 0; have hu := p.upper 0
  cases b <;> fin_cases i
  · exact ⟨hl,hu⟩
  · norm_num [CircularArc.spans]
  · exact ⟨le_rfl,hv.trans hu⟩
  · exact ⟨hl.trans hv,le_rfl⟩

/-- Omission of total time `d` from the parent changes displacement on any
circular arc by at most `2Ld`, irrespective of the number of parent intervals.
The factor two counts the linear pieces of a wrapping arc. -/
theorem arc_missing_displacement {f : ℝ → V} {L : ℝ} (hL : 0 ≤ L)
    (lip : ∀ x y, x ∈ Icc (0:ℝ) 7 → y ∈ Icc (0:ℝ) 7 → ‖f y-f x‖ ≤ L*|y-x|)
    {r : ℕ} (p : Layout 7 r) (a : CircularArc) :
    ‖displacement f a.spans-displacement f (cross p.spans a.spans)‖ ≤ 2*L*(7-mass p.spans) := by
  let D (j : Fin 2) := displacement f (fun i => (p.spans i).clip (a.spans j))
  have he : displacement f (cross p.spans a.spans) = ∑ j, D j := by
    rw [displacement, Fintype.sum_prod_type, Finset.sum_comm]
    rfl
  rw [he,displacement,← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply (Finset.sum_le_sum (fun (j : Fin 2) _ =>
    gap_on_span hL lip p (a.spans j) (arc_span_bounds a j).1 (a.valid_span j) (arc_span_bounds a j).2)).trans_eq
  simp; ring

/-- If a short arc admits a common additive projection measuring every
subfragment from below, the same projection measures its retained mass.
At the reading seam the projections at times zero and seven agree. -/
theorem short_mass_of_projection {γ : ℝ → V} {ρ k : ℝ} (hk : 0 < k)
    (proj : ℝ → V →+ ℝ) (wrap : proj 7 = proj 0)
    (bound : ∀ a v, proj a v ≤ 2*‖v‖)
    (gain : ∀ {a s t : ℝ}, s ∈ Icc (0:ℝ) 7 → t ∈ Icc (0:ℝ) 7 →
      |s-a| ≤ ρ → |t-a| ≤ ρ → s ≤ t → k*(t-s) ≤ proj a (γ t-γ s))
    {r : ℕ} (p : Layout 7 r) (a : CircularArc) (hl : mass a.spans ≤ ρ) :
    mass (cross p.spans a.spans) ≤ (2/k)*‖displacement γ (cross p.spans a.spans)‖ := by
  obtain ⟨c,hc⟩ : ∃ c : ℝ, ∀ i (s t : ℝ), (a.spans i).1 ≤ s → t ≤ (a.spans i).2 → s ≤ t →
      k*(t-s) ≤ proj c (γ t-γ s) := by
    obtain ⟨b,I⟩ := a
    have ho := I.valid_span 0
    change (I.spans 0).1 ≤ (I.spans 0).2 at ho
    have hlo := I.lower 0
    have hhi := I.upper 0
    cases b
    · simp only [CircularArc.mass_eq,Bool.false_eq_true,↓reduceIte] at hl
      refine ⟨(I.spans 0).1,fun i s t hs ht hst => ?_⟩
      fin_cases i
      · change (I.spans 0).1 ≤ s at hs
        change t ≤ (I.spans 0).2 at ht
        apply gain ⟨by linarith,by linarith⟩ ⟨by linarith,by linarith⟩ _ _ hst <;>
          exact abs_le.mpr ⟨by linarith, by linarith⟩
      · change 7 ≤ s at hs
        change t ≤ 7 at ht
        have he : s=t := by linarith
        simp [he]
    · simp only [CircularArc.mass_eq,↓reduceIte] at hl
      refine ⟨0,fun i s t hs ht hst => ?_⟩
      fin_cases i
      · change 0 ≤ s at hs
        change t ≤ (I.spans 0).1 at ht
        apply gain ⟨by linarith,by linarith⟩ ⟨by linarith,by linarith⟩ _ _ hst <;>
          exact abs_le.mpr ⟨by linarith, by linarith⟩
      · change (I.spans 0).2 ≤ s at hs
        change t ≤ 7 at ht
        rw [←wrap]
        apply gain ⟨by linarith,by linarith⟩ ⟨by linarith,by linarith⟩ _ _ hst <;>
          exact abs_le.mpr ⟨by linarith, by linarith⟩
  let C := cross p.spans a.spans
  have piece (i : Fin r × Fin 2) : k*(C i).length ≤ proj c (γ (C i).2-γ (C i).1) := by
    rcases (Span.valid_clip (p.spans i.1) (a.spans i.2)).eq_or_lt with he | ht
    · change (C i).1=(C i).2 at he; simp [Span.length,he]
    · have hmin : (C i).1 < min (p.spans i.1).2 (a.spans i.2).2 :=
        (lt_max_iff.mp ht).resolve_left (lt_irrefl _)
      exact hc i.2 _ _ (le_max_right _ _) (max_le (hmin.le.trans (min_le_right _ _)) (min_le_right _ _)) ht.le
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => piece i)
  rw [← Finset.mul_sum,← map_sum] at h
  change k*mass C ≤ proj c (displacement γ C) at h
  have hb := bound c (displacement γ C)
  rw [div_mul_eq_mul_div,le_div_iff₀ hk]
  linarith

end WellNestedWordProblem.MCFG.FiniteRank
