import KanazawaSalvati.RankThree.ShortArcs

/-!
An almost neutral smaller operand at an almost full parent is supported
in a short circular arc. Compactness reduces this to the Jordan property
at a full parent. The common projection then bounds loss by displacement.
-/

namespace WellNestedWordProblem.MCFG.RankThree

open Set MeasureTheory BigOperators

theorem cover_eq_of_subset_mass {ι κ : Type*} [Fintype ι] [Fintype κ]
    {I : ι → Span} {J : κ → Span}
    (hi : ∀ i, (I i).Valid) (hj : ∀ j, (J j).Valid)
    (hdi : DisjointSpans I) (hdj : DisjointSpans J)
    (hs : cover I ⊆ cover J) (hm : mass I = mass J) : cover I = cover J := by
  apply Set.Subset.antisymm hs
  apply (mass_cross_eq_iff hj hdj hdi).mp
  rw [← volumeReal_cover (cross J I) (fun _ => Span.valid_clip _ _) (disjoint_cross hdj hdi),
    cover_cross, Set.inter_eq_right.mpr hs, volumeReal_cover I hi hdi, hm]

theorem layout_mass_le {r : ℕ} (p : Layout 7 r) : mass p.spans ≤ 7 := by
  let I : Unit → Span := fun _ => (0,7)
  have hs : cover I = Ico 0 7 := by ext x; simp [I, Span.carrier]
  have hm : mass I = 7 := by norm_num [I,mass,Span.length]
  have hsub := p.cover_subset
  rw [← hs] at hsub
  exact (mass_mono p.valid_span (fun _ => by norm_num [I,Span.Valid]) p.disjoint
    (fun i j h => False.elim (h (Subsingleton.elim i j))) hsub).trans_eq hm

theorem layout_full_of_mass {r : ℕ} (p : Layout 7 r) (h : mass p.spans = 7) :
    cover p.spans = Ico 0 7 := by
  let I : Unit → Span := fun _ => (0,7)
  have hs : cover I = Ico 0 7 := by ext x; simp [I, Span.carrier]
  have hm : mass I = 7 := by norm_num [I,mass,Span.length]
  rw [← hs]
  exact cover_eq_of_subset_mass p.valid_span (fun _ => by norm_num [I,Span.Valid]) p.disjoint
    (fun i j h => False.elim (h (Subsingleton.elim i j))) (hs ▸ p.cover_subset) (h.trans hm.symm)

theorem nonzero_arc (f : Profile) (hz : ∀ i, f (corner i) = 0) (hf : ‖f‖ < 1/100)
    (a : CircularArc) (hl : 0 < mass a.spans) (hu : mass a.spans < 7) :
    displacement (curve f) a.spans ≠ 0 := by
  intro h0
  have hlower : (a.2.spans 0).1 ∈ Icc (0 : ℝ) 7 :=
    ⟨a.2.lower 0, (a.2.valid_span 0).trans (a.2.upper 0)⟩
  have hupper : (a.2.spans 0).2 ∈ Icc (0 : ℝ) 7 :=
    ⟨(a.2.lower 0).trans (a.2.valid_span 0), a.2.upper 0⟩
  have he : curve f (a.2.spans 0).1 = curve f (a.2.spans 0).2 := by
    rw [CircularArc.disp_eq (curve_closed f hz)] at h0
    split_ifs at h0 <;> [exact sub_eq_zero.mp h0; exact (sub_eq_zero.mp h0).symm]
  have hh := curve_injective_circular f hz hf hlower hupper (a.2.valid_span 0) he
  rw [CircularArc.mass_eq] at hl hu
  rcases hh with he | ⟨he1,he2⟩
  · rw [he] at hl hu
    split_ifs at hl hu <;> linarith
  · rw [he1,he2] at hl hu
    split_ifs at hl hu <;> linarith

theorem mass_le_of_short_arc {r : ℕ} (f : Profile) (hz : ∀ i, f (corner i) = 0)
    (p : Layout 7 r) (a : CircularArc) (ha : mass a.spans ≤ 1/2) :
    mass (cross p.spans a.spans) ≤ 3 * ‖displacement (curve f) (cross p.spans a.spans)‖ := by
  obtain ⟨c,hc⟩ := a.short_projection f hz ha
  let C := cross p.spans a.spans
  have hgain (ij : Fin r × Fin 2) :
      (C ij).length ≤ projection c (curve f (C ij).2 - curve f (C ij).1) := by
    by_cases hzero : (C ij).1 = (C ij).2
    · simp [Span.length, hzero]
    · have hv : (C ij).1 ≤ (C ij).2 := Span.valid_clip _ _
      have hlt := lt_of_le_of_ne hv hzero
      have hlo : (a.spans ij.2).1 ≤ (C ij).1 := le_max_right _ _
      have hhi : (C ij).2 ≤ (a.spans ij.2).2 := by
        change max (C ij).1 (min (p.spans ij.1).2 (a.spans ij.2).2) ≤ (a.spans ij.2).2
        have hmin : (C ij).1 < min (p.spans ij.1).2 (a.spans ij.2).2 := by
          exact (lt_max_iff.mp hlt).resolve_left (lt_irrefl _)
        exact max_le (hmin.le.trans (min_le_right _ _)) (min_le_right _ _)
      exact hc ij.2 _ _ hlo hhi hv
  change mass C ≤ _
  calc
    mass C ≤ ∑ ij, projection c (curve f (C ij).2 - curve f (C ij).1) :=
      Finset.sum_le_sum fun ij _ => hgain ij
    _ = projection c (displacement (curve f) C) := by simp [displacement]
    _ ≤ |projection c (displacement (curve f) C)| := le_abs_self _
    _ ≤ _ := projection_bound _ _

theorem uniform_fork_bound (r : ℕ) (f : Profile) (hz : ∀ i, f (corner i) = 0)
    (hf : ‖f‖ < 1/100) :
    ∃ δ > 0, ∃ e > 0, ∀ (p : Layout 7 r) (a : CircularArc),
      7 - mass p.spans ≤ δ →
      mass (cross p.spans a.spans) ≤ mass p.spans / 2 →
      ‖displacement (curve f) (cross p.spans a.spans)‖ ≤ e →
      mass (cross p.spans a.spans) ≤ 3 * ‖displacement (curve f) (cross p.spans a.spans)‖ := by
  let S := Layout 7 r × CircularArc
  let K : Set S := {x | 1/2 ≤ mass x.2.spans ∧
    mass (cross x.1.spans x.2.spans) ≤ mass x.1.spans / 2}
  let D (x : S) := 7 - mass x.1.spans + ‖displacement (curve f) (cross x.1.spans x.2.spans)‖
  have hcross (i : Fin r × Fin 2) : Continuous (fun x : S => cross x.1.spans x.2.spans i) :=
    continuous_clip ((Layout.continuous_spans i.1).comp continuous_fst)
      ((CircularArc.endpoints_continuous i.2).comp continuous_snd)
  have hcM : Continuous (fun x : S => mass x.1.spans) :=
    (continuous_mass Layout.continuous_spans).comp continuous_fst
  have hcK : IsClosed K :=
    (isClosed_le continuous_const ((continuous_mass CircularArc.endpoints_continuous).comp continuous_snd)).inter
      (isClosed_le (continuous_mass hcross) (hcM.div_const 2))
  have hcD : Continuous D := (continuous_const.sub hcM).add
    (continuous_displacement (continuous_curve f) hcross).norm
  have hpos : ∀ x ∈ K, 0 < D x := by
    rintro ⟨p,a⟩ ⟨hl,hu⟩
    have hp := layout_mass_le p
    by_cases hmass : mass p.spans = 7
    · have he : cover (cross p.spans a.spans) = cover a.spans := by
        rw [cover_cross,layout_full_of_mass p hmass, Set.inter_eq_right.mpr a.cover_subset]
      have hδ : ∀ {E : Type} [AddCommGroup E] (F : ℝ → E),
          displacement F (cross p.spans a.spans) = displacement F a.spans := fun F =>
        displacement_ext F (fun _ => Span.valid_clip _ _) a.valid_span
          (disjoint_cross p.disjoint a.disjoint) a.disjoint he
      have hm : mass (cross p.spans a.spans) = mass a.spans := hδ id
      have ha : mass a.spans < 7 := by linarith
      have hne := nonzero_arc f hz hf a (by linarith) ha
      dsimp [D]
      rw [hmass,sub_self,zero_add,hδ]
      exact norm_pos_iff.mpr hne
    · have hlt := lt_of_le_of_ne hp hmass
      dsimp [D]
      linarith [norm_nonneg (displacement (curve f) (cross p.spans a.spans))]
  by_cases hK : K.Nonempty
  · obtain ⟨x,hx,hmin⟩ := hcK.isCompact.exists_isMinOn hK hcD.continuousOn
    have hdx := hpos x hx
    refine ⟨D x/4, by positivity, D x/4, by positivity, fun p a hp hu he => ?_⟩
    apply mass_le_of_short_arc f hz p a
    by_contra hp'
    have hk : (p,a) ∈ K := ⟨(lt_of_not_ge hp').le,hu⟩
    have hle := hmin hk
    change D x ≤ D (p,a) at hle
    dsimp [D] at *
    linarith
  · refine ⟨1,zero_lt_one,1,zero_lt_one,fun p a _ hu _ => ?_⟩
    apply mass_le_of_short_arc f hz p a
    exact le_of_not_gt fun hh => hK ⟨(p,a),hh.le,hu⟩

end WellNestedWordProblem.MCFG.RankThree
