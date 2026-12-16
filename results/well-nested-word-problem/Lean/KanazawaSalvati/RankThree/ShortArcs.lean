import KanazawaSalvati.RankThree.Curve

/-!
A common increasing projection on every sufficiently short circular arc.
The cut describing a circular arc uses two ordered endpoints and one bit
indicating which side of the cut to retain.
-/

namespace WellNestedWordProblem.MCFG.RankThree

open Set BigOperators
open scoped Topology

def axisCoefficients : Fin 3 → Plane := ![(2,-1),(-1,2),(-1,-1)]

noncomputable def projection (c : Fin 3) : Plane →+ ℝ where
  toFun p := (axisCoefficients c).1*p.1 + (axisCoefficients c).2*p.2
  map_zero' := by simp
  map_add' _ _ := by simp [Prod.add_def]; ring

theorem projection_smul (c : Fin 3) (x : ℝ) (p : Plane) :
    projection c (x • p) = x * projection c p := by
  change _ = x * ((axisCoefficients c).1*p.1 + (axisCoefficients c).2*p.2)
  simp [projection, Prod.smul_def, smul_eq_mul]
  ring

theorem projection_bound (c : Fin 3) (p : Plane) :
    |projection c p| ≤ 3 * ‖p‖ := by
  have hx : |p.1| ≤ ‖p‖ := by simp [Prod.norm_def, Real.norm_eq_abs]
  have hy : |p.2| ≤ ‖p‖ := by simp [Prod.norm_def, Real.norm_eq_abs]
  have h := abs_add_le ((axisCoefficients c).1*p.1) ((axisCoefficients c).2*p.2)
  rw [abs_mul, abs_mul] at h
  change |projection c p| ≤ _
  fin_cases c <;> norm_num [projection, axisCoefficients] at h ⊢ <;> linarith [norm_nonneg p]

def chartFor : Fin 7 → Fin 3 := ![0,1,1,2,2,0,0]

def IncreasingPiece (c : Fin 3) (i : Fin 7) : Prop :=
  projection c (normal i) = 0 ∧ 1 ≤ projection c (direction i)

theorem own_chart (i : Fin 7) : IncreasingPiece (chartFor i) i := by
  fin_cases i <;> norm_num [IncreasingPiece, projection, chartFor, axisCoefficients, normal, direction]

theorem next_chart (i j : Fin 7) (h : j.val = i.val+1) : IncreasingPiece (chartFor i) j := by
  fin_cases i <;> fin_cases j <;> norm_num at h <;>
    norm_num [IncreasingPiece, projection, chartFor, axisCoefficients, normal, direction]

theorem gain_of_piece (f : Profile) (hz : ∀ i, f (corner i) = 0)
    {c : Fin 3} {i : Fin 7} (hc : IncreasingPiece c i) {s t : ℝ}
    (hs : s ∈ Icc (i.val : ℝ) (i.val+1)) (ht : t ∈ Icc (i.val : ℝ) (i.val+1)) (hle : s ≤ t) :
    t-s ≤ projection c (curve f t - curve f s) := by
  rw [curve_on_piece f hz ht, curve_on_piece f hz hs]
  simp only [map_sub, map_add, projection_smul, hc.1, mul_zero, add_zero]
  have H := mul_le_mul_of_nonneg_left hc.2 (sub_nonneg.mpr hle)
  linarith

theorem short_interval_chart (f : Profile) (hz : ∀ i, f (corner i) = 0) {a b : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ 7) (hab : a ≤ b) (hl : b-a ≤ 1/2) :
    ∃ c : Fin 3, ∀ s t, a ≤ s → t ≤ b → s ≤ t →
      t-s ≤ projection c (curve f t - curve f s) := by
  obtain ⟨i,hi⟩ := exists_piece ⟨ha,hab.trans hb⟩
  obtain ⟨j,hj⟩ := exists_piece ⟨ha.trans hab,hb⟩
  have hm : b ≤ i.val+2 := by linarith [hi.2]
  refine ⟨chartFor i,fun s t has htb hst => ?_⟩
  have hs' : (i.val : ℝ) ≤ s := hi.1.trans has
  by_cases ht' : t ≤ (i.val : ℝ)+1
  · exact gain_of_piece f hz (own_chart i) ⟨hs',hst.trans ht'⟩ ⟨hs'.trans hst,ht'⟩ hst
  have hjval : (j.val : ℝ) = (i.val : ℝ)+1 := by
    have hlow : (i.val : ℝ) < j.val := by linarith [hj.2]
    have hhigh : (j.val : ℝ) < i.val+2 := by linarith [hj.1, hi.2]
    have hlo : i.val < j.val := by exact_mod_cast hlow
    have hhi : j.val < i.val+2 := by exact_mod_cast hhigh
    exact_mod_cast (by omega : j.val = i.val+1)
  have hc := next_chart i j (by exact_mod_cast hjval)
  have htl : t ∈ Icc (j.val : ℝ) (j.val+1) := ⟨by linarith,by linarith⟩
  by_cases hss : (i.val : ℝ)+1 ≤ s
  · exact gain_of_piece f hz hc ⟨by linarith, hst.trans htl.2⟩ htl hst
  · let m : ℝ := (i.val : ℝ)+1
    have hs_m : s ≤ m := le_of_not_ge hss
    have hm_t : m ≤ t := (lt_of_not_ge ht').le
    have h₁ := gain_of_piece f hz (own_chart i) ⟨hs',hs_m⟩
      (show m ∈ Icc (i.val : ℝ) (i.val+1) from ⟨by dsimp [m]; linarith,le_rfl⟩) hs_m
    have h₂ := gain_of_piece f hz hc
      (show m ∈ Icc (j.val : ℝ) (j.val+1) from ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩)
      htl hm_t
    simp only [map_sub] at h₁ h₂ ⊢
    linarith

abbrev CircularArc := Bool × Layout 7 1

namespace CircularArc

def spans (a : CircularArc) (i : Fin 2) : Span :=
  if a.1 then
    if i = 0 then (0,(a.2.spans 0).1) else ((a.2.spans 0).2,7)
  else
    if i = 0 then a.2.spans 0 else (7,7)

theorem endpoints_continuous (i : Fin 2) : Continuous (fun a : CircularArc => a.spans i) := by
  rw [continuous_prod_of_discrete_left]
  intro b
  cases b <;> fin_cases i <;> norm_num [spans]
  · exact ⟨(Layout.continuous_spans 0).fst,(Layout.continuous_spans 0).snd⟩
  · exact continuous_const
  · exact ⟨continuous_const, (Layout.continuous_spans 0).fst⟩
  · exact ⟨(Layout.continuous_spans 0).snd, continuous_const⟩

theorem valid_span (a : CircularArc) (i : Fin 2) : (a.spans i).Valid := by
  obtain ⟨b,a⟩ := a
  cases b <;> fin_cases i <;> simp [spans,Span.Valid] <;>
    first | exact a.valid_span 0 | exact a.lower 0 | exact a.upper 0

theorem disjoint (a : CircularArc) : DisjointSpans a.spans := by
  obtain ⟨b,a⟩ := a
  intro i j h
  have h01 : (spans (b,a) 0).2 ≤ (spans (b,a) 1).1 := by
    cases b <;> simp [spans] <;> first | exact a.upper 0 | exact a.valid_span 0
  fin_cases i <;> fin_cases j
  · exact False.elim (h rfl)
  · exact disjoint_of_order h01
  · exact (disjoint_of_order h01).symm
  · exact False.elim (h rfl)

theorem cover_subset (a : CircularArc) : cover a.spans ⊆ Ico 0 7 := by
  intro x hx
  obtain ⟨i,hi⟩ := (mem_cover a.spans x).mp hx
  obtain ⟨b,a⟩ := a
  cases b <;> fin_cases i <;> norm_num [spans, Span.carrier] at hi <;> norm_num
  · exact ⟨(a.lower 0).trans hi.1, hi.2.trans_le (a.upper 0)⟩
  · exact ⟨hi.1,hi.2.trans_le ((a.valid_span 0).trans (a.upper 0))⟩
  · exact ⟨((a.lower 0).trans (a.valid_span 0)).trans hi.1,hi.2⟩

theorem mass_eq (a : CircularArc) :
    mass a.spans = if a.1 then (a.2.spans 0).1 + 7 - (a.2.spans 0).2
      else (a.2.spans 0).2 - (a.2.spans 0).1 := by
  obtain ⟨b,p⟩ := a
  cases b <;> simp [mass, Fin.sum_univ_two, spans, Span.length]

theorem disp_eq {E : Type*} [AddCommGroup E] {f : ℝ → E} (hf : f 0 = f 7) (a : CircularArc) :
    displacement f a.spans =
      if a.1 then f (a.2.spans 0).1 - f (a.2.spans 0).2
      else f (a.2.spans 0).2 - f (a.2.spans 0).1 := by
  obtain ⟨b,p⟩ := a
  cases b
  · simp [displacement, Fin.sum_univ_two, spans]
  · simp [displacement, Fin.sum_univ_two, spans, hf]
    abel

theorem short_projection (f : Profile) (hz : ∀ i, f (corner i) = 0)
    {a : CircularArc} (ha : mass a.spans ≤ 1/2) :
    ∃ c : Fin 3, ∀ i (s t : ℝ), (a.spans i).1 ≤ s → t ≤ (a.spans i).2 → s ≤ t →
      t-s ≤ projection c (curve f t - curve f s) := by
  obtain ⟨b,p⟩ := a
  cases b
  · have hv := p.valid_span 0
    have hn := p.lower 0
    have hu := p.upper 0
    simp only [mass_eq, Bool.false_eq_true, ↓reduceIte] at ha
    obtain ⟨c,hc⟩ := short_interval_chart f hz hn hu hv ha
    refine ⟨c,fun i s t hs ht hst => ?_⟩
    fin_cases i
    · exact hc s t hs ht hst
    · have he : s = t := by
        change 7 ≤ s at hs
        change t ≤ 7 at ht
        linarith
      simp [he]
  · have hv : (p.spans 0).1 ≤ (p.spans 0).2 := p.valid_span 0
    have hn := p.lower 0
    have hu := p.upper 0
    simp only [mass_eq, ↓reduceIte] at ha
    refine ⟨0,fun i s t hs ht hst => ?_⟩
    fin_cases i
    · change 0 ≤ s at hs
      change t ≤ (p.spans 0).1 at ht
      apply gain_of_piece f hz (i := 0) (own_chart 0) _ _ hst <;>
        norm_num <;> constructor <;> linarith
    · change (p.spans 0).2 ≤ s at hs
      change t ≤ 7 at ht
      apply gain_of_piece f hz (i := 6) (own_chart 6) _ _ hst <;>
        norm_num <;> constructor <;> linarith

end CircularArc

end WellNestedWordProblem.MCFG.RankThree
