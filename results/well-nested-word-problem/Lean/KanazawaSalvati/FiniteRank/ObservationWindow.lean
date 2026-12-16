import KanazawaSalvati.FiniteRank.Observations

/-! Finite-dimensional separation of infeasible observation arrays, followed
by a uniform forward-time window and arbitrarily fine simultaneous grids. -/

namespace WellNestedWordProblem.MCFG.FiniteRank

open WellNestedWordProblem.MCFG.RankThree Set Filter
open scoped Topology

/-- If exact observations of rank r are infeasible, any approximately balanced
array of rank r+1 must use all its components at some observed time. One
positive tolerance measures both the errors and the separation. -/
theorem observation_separation {r : ℕ} {T : ℝ} {B : PlanePath} (hc : Continuous B)
    {D : Finset (Icc (0:ℝ) T)} (hn : ¬ HasObservations r B D) :
    ∃ δ > 0, ∀ P : D → Layout 7 (r+1), ObservesWithin B δ P → ∃ t : D, Wide (P t) δ := by
  classical
  let K : Set (ℝ × (D → Layout 7 (r+1))) := {x |
    ObservesWithin B x.1 x.2 ∧ ∀ t, ¬ Wide (x.2 t) x.1}
  have ev (t : D) : Continuous (fun x : ℝ × (D → Layout 7 (r+1)) => x.2 t) :=
    (continuous_apply t).comp continuous_snd
  have wideOpen (t : D) : IsOpen {x : ℝ × (D → Layout 7 (r+1)) | Wide (x.2 t) x.1} := by
    have coords i := (Layout.continuous_spans i).comp (ev t)
    unfold Wide
    simp only [Set.ofPred_and,Set.ofPred_forall]
    refine (isOpen_iInter_of_finite fun i => isOpen_lt continuous_fst ((coords i).snd.sub (coords i).fst)).inter ?_
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      isOpen_iInter_of_finite fun _ => isOpen_lt ((coords i).snd.add continuous_fst) (coords j).fst
  have compactProjection : IsClosed (Prod.fst '' K) := by
    apply isClosedMap_fst_of_compactSpace
    change IsClosed ({x : ℝ × (D → Layout 7 (r+1)) | ObservesWithin B x.1 x.2} ∩ {x : ℝ × (D → Layout 7 (r+1)) | ∀ t, ¬ Wide (x.2 t) x.1})
    exact (isClosed_observesWithin D hc).inter (by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun t => (wideOpen t).isClosed_compl)
  have hzero : 0 ∈ (Prod.fst '' K)ᶜ := by
    rintro ⟨⟨e,P⟩,⟨obs,narrow⟩,he⟩
    change e = 0 at he
    subst e
    choose S matchCover using fun t => reduce_layout (P t) (narrow t)
    have eqD {E : Type} [AddCommGroup E] (f : ℝ → E) t :=
      displacement_ext f (S t).valid_span (P t).valid_span (S t).disjoint (P t).disjoint (matchCover t)
    exact hn ⟨S,fun t => by rw [show mass (S t).spans = _ from eqD id t]; exact obs.1 t,
      fun t => by rw [eqD B t]; exact obs.2.1 t,
      fun s t hst => by rw [matchCover,matchCover]; exact obs.2.2 _ _ hst⟩
  obtain ⟨e,he,ball⟩ := Metric.isOpen_iff.mp compactProjection.isOpen_compl 0 hzero
  refine ⟨e/2,by positivity,fun P obs => ?_⟩
  by_contra! narrow
  apply ball (a := e/2) ?_ ⟨(e/2,P),⟨obs,narrow⟩,rfl⟩
  rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos (by positivity)]
  linarith

/-- All old times admit right windows of the same length without reaching T. -/
theorem observation_window_duration {T δ : ℝ} {D : Finset (Icc (0:ℝ) T)}
    (hδ : 0 < δ) (early : ∀ t ∈ D, t.val < T) :
    ∃ d > 0, 32*d < δ ∧ ∀ t ∈ D, t.val+d < T := by
  have ends : ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ t : D, d < T-t.val.val :=
    Filter.eventually_all.mpr fun t =>
      (gt_mem_nhds (sub_pos.mpr (early t.val t.prop))).filter_mono nhdsWithin_le_nhds
  have small : ∀ᶠ d : ℝ in 𝓝[>] 0, d < δ/32 :=
    (gt_mem_nhds (by positivity : 0 < δ/32)).filter_mono nhdsWithin_le_nhds
  have pos : ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d := self_mem_nhdsWithin
  obtain ⟨d,hd,hs,he⟩ := (pos.and (small.and ends)).exists
  exact ⟨d,hd,by linarith,fun t ht => by linarith [he ⟨t,ht⟩]⟩

/-- The right endpoint associated to an old observation. -/
def rightTime {T d : ℝ} {D : Finset (Icc (0:ℝ) T)} (hd : 0 < d)
    (room : ∀ t ∈ D, t.val+d < T) (s : D) : Icc (0:ℝ) T :=
  ⟨s.val.val+d,add_nonneg s.val.prop.1 hd.le,(room _ s.prop).le⟩

/-- The coarse array retained before choosing a finer interpolation mesh. -/
noncomputable def windowEnds {T d : ℝ} (D : Finset (Icc (0:ℝ) T)) (hd : 0 < d)
    (room : ∀ t ∈ D, t.val+d < T) : Finset (Icc (0:ℝ) T) :=
  D ∪ Finset.univ.image (rightTime hd room)

theorem mem_windowEnds_left {T d : ℝ} {D : Finset (Icc (0:ℝ) T)} (hd : 0 < d)
    (room : ∀ t ∈ D, t.val+d < T) (s : D) : s.val ∈ windowEnds D hd room :=
  Finset.mem_union_left _ s.prop

theorem mem_windowEnds_right {T d : ℝ} {D : Finset (Icc (0:ℝ) T)} (hd : 0 < d)
    (room : ∀ t ∈ D, t.val+d < T) (s : D) : rightTime hd room s ∈ windowEnds D hd room :=
  Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ s))

/-- One common subdivision length serves every old time; each tagged node
belongs to the assembled observation array. -/
structure WindowGrid {T d : ℝ} (D : Finset (Icc (0:ℝ) T)) (hd : 0 < d)
    (room : ∀ t ∈ D, t.val+d < T) (Δ : ℝ) where
  n : ℕ
  positive : 0 < n
  mesh : d/n ≤ Δ
  times : Finset (Icc (0:ℝ) T)
  extend : windowEnds D hd room ⊆ times
  early : ∀ t ∈ times, t.val < T
  node (s : D) (j : ℕ) (hj : j ≤ n) : times
  node_time (s : D) (j : ℕ) (hj : j ≤ n) : (node s j hj).val.val = s.val.val+j*(d/n)

theorem refine_windows {T d Δ : ℝ} {D : Finset (Icc (0:ℝ) T)} (hd : 0 < d)
    (room : ∀ t ∈ D, t.val+d < T) (hΔ : 0 < Δ) : Nonempty (WindowGrid D hd room Δ) := by
  classical
  obtain ⟨n,hn⟩ := exists_nat_gt (d/Δ)
  have hn' : 0 < (n:ℝ) := (div_pos hd hΔ).trans hn
  have mesh : d/n ≤ Δ := (div_le_iff₀ hn').mpr (by linarith [(div_lt_iff₀ hΔ).mp hn])
  let step := d/(n:ℝ)
  have hstep : 0 < step := div_pos hd hn'
  have hlen : (n:ℝ)*step=d := by dsimp [step]; field_simp
  have limit (s : D) (j : Fin (n+1)) : s.val.val+j.val*step < T := by
    have h : (j.val:ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ j.isLt
    linarith [mul_le_mul_of_nonneg_right h hstep.le,room s.val s.prop]
  let tags := D × Fin (n+1)
  let coord (p : tags) : Icc (0:ℝ) T := ⟨p.1.val.val+p.2.val*step,
    add_nonneg p.1.val.prop.1 (mul_nonneg (Nat.cast_nonneg _) hstep.le),(limit _ _).le⟩
  let times := windowEnds D hd room ∪ Finset.univ.image coord
  have node_mem (s : D) (j : Fin (n+1)) : coord (s,j) ∈ times :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  refine ⟨⟨n,by exact_mod_cast hn',mesh,times,Finset.subset_union_left,?_,
    fun s j hj => ⟨coord (s,⟨j,Nat.lt_succ_of_le hj⟩),node_mem _ _⟩,fun _ _ _ => rfl⟩⟩
  intro t ht
  rcases Finset.mem_union.mp ht with he | hn
  · rcases Finset.mem_union.mp he with hs | he
    · linarith [room t hs]
    · obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp he
      exact room s.val s.prop
  · obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hn
    exact limit _ _

/-- Clock used by interpolation, extended to all natural indices. -/
noncomputable def WindowGrid.clock {T d Δ : ℝ} {D : Finset (Icc (0:ℝ) T)} {hd room}
    (g : WindowGrid D (d := d) hd room Δ) (s : D) (j : ℕ) := s.val.val+j*(d/g.n)

theorem WindowGrid.clock_mono {T d Δ : ℝ} {D : Finset (Icc (0:ℝ) T)} {hd room}
    (g : WindowGrid D (d := d) hd room Δ) (s : D) : StrictMono (g.clock s) := by
  intro i j hij
  unfold clock
  apply add_lt_add_right
  apply mul_lt_mul_of_pos_right (by exact_mod_cast hij)
  exact div_pos hd (by exact_mod_cast g.positive)

theorem WindowGrid.clock_last {T d Δ : ℝ} {D : Finset (Icc (0:ℝ) T)} {hd room}
    (g : WindowGrid D (d := d) hd room Δ) (s : D) : g.clock s g.n = s.val.val+d := by
  have hn : (g.n:ℝ) ≠ 0 := by exact_mod_cast g.positive.ne'
  unfold clock; field_simp

@[simp] theorem WindowGrid.clock_zero {T d Δ : ℝ} {D : Finset (Icc (0:ℝ) T)} {hd room}
    (g : WindowGrid D (d := d) hd room Δ) (s : D) : g.clock s 0 = s.val.val := by simp [clock]

theorem WindowGrid.clock_mesh {T d Δ : ℝ} {D : Finset (Icc (0:ℝ) T)} {hd room}
    (g : WindowGrid D (d := d) hd room Δ) (s : D) (j : ℕ) :
    g.clock s (j+1)-g.clock s j ≤ Δ := by
  simp only [clock,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
  linarith [g.mesh]

end WellNestedWordProblem.MCFG.FiniteRank
