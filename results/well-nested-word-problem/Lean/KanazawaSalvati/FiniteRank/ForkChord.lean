import KanazawaSalvati.FiniteRank.PolygonResult

/-! At full support a fork measures the shorter of the two arcs joining any
two parameters. Thus the fork estimate itself separates the points of the
parameter circle and bounds its distance by the image chord. -/
namespace WellNestedWordProblem.MCFG.FiniteRank
open WellNestedWordProblem.MCFG.RankThree Set

private theorem full_layout (r : ℕ) (hr : 0 < r) : ∃ P : Layout 7 r, mass P.spans = 7 := by
  cases r with
  | zero => omega
  | succ n =>
    let I (i : Fin (n+1)) : Span := (if i=0 then 0 else 7, 7)
    refine ⟨Layout.ofSpans I (fun i => by simp [I]; split_ifs <;> norm_num)
      (fun i => le_rfl) (fun i => by simp [Span.Valid,I]; split_ifs <;> norm_num)
      (fun i j hij => by
        have h : j ≠ 0 := fun he => by subst j; exact Fin.not_lt_zero i hij
        simp [I,h]),?_⟩
    simp [mass,Span.length,I,Fin.sum_univ_succ]
    ring

theorem Fork.arc_bound {γ : PlanePath} {r : ℕ} {T E K : ℝ} (hf : Fork r γ T E K)
    (hr : 0 < r) (hT : 0 ≤ T) (a : CircularArc) (half : mass a.spans ≤ 7/2)
    (short : ‖displacement γ a.spans‖ ≤ E) :
    mass a.spans ≤ K*‖displacement γ a.spans‖ := by
  obtain ⟨p,hp⟩ := full_layout r hr
  have cover_eq : cover (cross p.spans a.spans) = cover a.spans := by
    rw [cover_cross,layout_full_of_mass p hp,Set.inter_eq_right.mpr a.cover_subset]
  have disp {V : Type} [AddCommGroup V] (f : ℝ → V) :
      displacement f (cross p.spans a.spans) = displacement f a.spans :=
    displacement_ext f (fun _ => Span.valid_clip _ _) a.valid_span
      (disjoint_cross p.disjoint a.disjoint) a.disjoint cover_eq
  have mass_eq : mass (cross p.spans a.spans) = mass a.spans := disp id
  simpa only [mass_eq,disp] using hf p a (by simpa [hp] using hT)
    (by rwa [mass_eq,hp]) (by rwa [disp])

/-- The shorter parameter arc is controlled whenever the chord is small. -/
theorem Fork.chord {γ : PlanePath} {r : ℕ} {T E K x y : ℝ} (hf : Fork r γ T E K)
    (hr : 0 < r) (hT : 0 ≤ T) (closed : γ 0 = γ 7)
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 7) (small : ‖γ y-γ x‖ ≤ E) :
    min (y-x) (7-(y-x)) ≤ K*‖γ y-γ x‖ := by
  let q : Layout 7 1 := ⟨fun _ => (⟨x,hx,hxy.trans hy⟩,⟨y,hx.trans hxy,hy⟩),
    fun _ => hxy,fun i j hij => False.elim (by omega)⟩
  let a : CircularArc := (decide (7-(y-x) < y-x),q)
  have hm : mass a.spans = min (y-x) (7-(y-x)) := by
    rw [CircularArc.mass_eq]
    by_cases h : 7-(y-x) < y-x
    · simp [a,q,Layout.spans,h,min_eq_right h.le]; ring
    · simp [a,q,Layout.spans,h,min_eq_left (le_of_not_gt h)]
  have hd : ‖displacement γ a.spans‖ = ‖γ y-γ x‖ := by
    rw [CircularArc.disp_eq closed]
    split <;> first | rfl | exact norm_sub_rev _ _
  have half : mass a.spans ≤ 7/2 := by
    rw [hm]; linarith [min_le_left (y-x) (7-(y-x)),min_le_right (y-x) (7-(y-x))]
  simpa only [hm,hd] using hf.arc_bound hr hT a half (hd.trans_le small)

/-- Global inverse Lipschitz bound, using the half circumference for long chords. -/
theorem Fork.chord_global {γ : PlanePath} {r : ℕ} {T E K x y : ℝ} (hf : Fork r γ T E K)
    (hr : 0 < r) (hT : 0 ≤ T) (hE : 0 < E) (closed : γ 0 = γ 7)
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 7) :
    min (y-x) (7-(y-x)) ≤ max K ((7/2)/E)*‖γ y-γ x‖ := by
  by_cases small : ‖γ y-γ x‖ ≤ E
  · exact (hf.chord hr hT closed hx hxy hy small).trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) (norm_nonneg _))
  · calc min (y-x) (7-(y-x)) ≤ 7/2 := by
          linarith [min_le_left (y-x) (7-(y-x)),min_le_right (y-x) (7-(y-x))]
         _ = ((7/2)/E)*E := (div_mul_cancel₀ _ hE.ne').symm
         _ ≤ ((7/2)/E)*‖γ y-γ x‖ := mul_le_mul_of_nonneg_left (le_of_not_ge small) (by positivity)
         _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _)

/-- Equal endpoints of a positive-length interval must be the cut at 0 and 7. -/
theorem Fork.eq_endpoints {γ : PlanePath} {r : ℕ} {T E K x y : ℝ} (hf : Fork r γ T E K)
    (hr : 0 < r) (hT : 0 ≤ T) (hE : 0 ≤ E) (closed : γ 0 = γ 7)
    (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ 7) (same : γ x = γ y) : x = 0 ∧ y = 7 := by
  have eq : γ y-γ x = 0 := sub_eq_zero.mpr same.symm
  have h := hf.chord hr hT closed hx hxy.le hy (by simpa [eq] using hE)
  simp only [eq,norm_zero,mul_zero,min_le_iff] at h
  rcases h with h|h <;> constructor <;> linarith

namespace Polygon

/-- Every positive-rank obstruction is a simple closed rational polygon. -/
theorem Obstruction.simple {r : ℕ} (C : Obstruction r) (hr : 0 < r) : InjOn C.curve (Ico 0 7) := by
  intro x hx y hy eq
  rcases lt_trichotomy x y with h|h|h
  · exact False.elim ((C.fork.eq_endpoints hr C.positive.le C.tol_pos.le C.closed hx.1 h hy.2.le eq).2.not_lt hy.2)
  · exact h
  · exact False.elim ((C.fork.eq_endpoints hr C.positive.le C.tol_pos.le C.closed hy.1 h hx.2.le eq.symm).2.not_lt hx.2)

end Polygon
end WellNestedWordProblem.MCFG.FiniteRank
