import KanazawaSalvati.FiniteRank.Transfer

/-! A finite observation certificate can be used directly at the first mass
crossings of a finite derivation. Only the endpoint arrays on the specified
finite set of times enter the positive-tolerance and transfer proofs. -/

namespace WellNestedWordProblem.MCFG.FiniteRank

open WellNestedWordProblem.MCFG.RankThree Set

/-- The supports are nested in time; mass and displacement have error at most ε. -/
def ObservesWithin {r : ℕ} {T : ℝ} {D : Finset (Icc (0:ℝ) T)}
    (γ : PlanePath) (ε : ℝ) (S : D → Layout 7 r) : Prop :=
  (∀ t, |mass (S t).spans - (7-t.val.val)| ≤ ε) ∧
  (∀ t, ‖displacement γ (S t).spans‖ ≤ ε) ∧
  ∀ s t, s ≤ t → cover (S t).spans ⊆ cover (S s).spans

/-- Feasibility on a given finite set of observation times. -/
def HasObservations (r : ℕ) (γ : PlanePath) {T : ℝ} (D : Finset (Icc (0:ℝ) T)) : Prop :=
  ∃ S : D → Layout 7 r, ObservesWithin γ 0 S

/-- A finite witness whose observations all leave positive time for another
rank-raising window. -/
def FiniteObstruction (r : ℕ) (γ : PlanePath) (T : ℝ) : Prop :=
  ∃ D : Finset (Icc (0:ℝ) T), (∀ t ∈ D, t.val < T) ∧ ¬ HasObservations r γ D

theorem isClosed_observesWithin {r : ℕ} {T : ℝ} (D : Finset (Icc (0:ℝ) T))
    {γ : PlanePath} (hc : Continuous γ) :
    IsClosed {x : ℝ × (D → Layout 7 r) | ObservesWithin γ x.1 x.2} := by
  have ev (t : D) : Continuous (fun x : ℝ × (D → Layout 7 r) => x.2 t) :=
    (continuous_apply t).comp continuous_snd
  simp only [ObservesWithin, Set.ofPred_and, Set.ofPred_forall]
  refine (isClosed_iInter fun t => isClosed_le ?_ continuous_fst).inter
    ((isClosed_iInter fun t => isClosed_le ?_ continuous_fst).inter
      (isClosed_iInter fun s => isClosed_iInter fun t => isClosed_iInter fun _ =>
        Layout.isClosed_subset.preimage ((ev t).prodMk (ev s))))
  · exact (((continuous_mass Layout.continuous_spans).comp (ev t)).sub continuous_const).abs
  · exact ((continuous_displacement hc Layout.continuous_spans).comp (ev t)).norm

/-- Infeasibility persists when both kinds of equality are relaxed by a common
positive tolerance. The compact factor of the projection is a *finite* product. -/
theorem observation_gap {r : ℕ} {T : ℝ} {γ : PlanePath} (hc : Continuous γ)
    {D : Finset (Icc (0:ℝ) T)} (hn : ¬ HasObservations r γ D) :
    ∃ ε > 0, ∀ S : D → Layout 7 r, ¬ ObservesWithin γ ε S := by
  let K : Set (ℝ × (D → Layout 7 r)) := {x | ObservesWithin γ x.1 x.2}
  have closed : IsClosed (Prod.fst '' K) :=
    isClosedMap_fst_of_compactSpace _ (isClosed_observesWithin D hc)
  have zero : 0 ∈ (Prod.fst '' K)ᶜ := by
    rintro ⟨⟨e,S⟩,h,he⟩
    change e = 0 at he
    exact hn ⟨S,he ▸ h⟩
  obtain ⟨d,hd,hball⟩ := Metric.isOpen_iff.mp closed.isOpen_compl 0 zero
  refine ⟨d/2,by positivity,fun S hS => hball (a := d/2) ?_ ⟨(d/2,S),hS,rfl⟩⟩
  rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos (by positivity)]
  linarith

/-- Successive first crossings preserve nesting, with the original precision
in both mass and displacement. No interpolation between observation times is needed. -/
theorem observesWithin_crossings {r : ℕ} {T ε : ℝ} {γ : PlanePath} (hT : T ≤ 7)
    (D : Finset (Icc (0:ℝ) T)) (hε : 0 ≤ ε) (P : SmallStepPath r γ T ε) :
    ObservesWithin γ ε (fun t : D => P.node (P.crossing hT t.val)) :=
  ⟨fun t => P.crossing_error hT hε t.val,fun _ => P.balance _,
    fun _ _ h => P.nested_le (P.crossing_mono hT h)⟩

/-- A finite infeasibility certificate excludes every sufficiently close, finely timed walk. -/
theorem excludes_fine_walks_of_no_observations {r : ℕ} {γ : PlanePath} {T E K : ℝ}
    (hc : Continuous γ) (hT : T ≤ 7) (hE : 0 < E) (hK : 0 ≤ K)
    (hfork : Fork r γ T E K) {D : Finset (Icc (0:ℝ) T)} (hn : ¬ HasObservations r γ D) :
    ∃ η > 0, ∃ τ > 0, ∀ {h : ℝ} {z : Plane} (W : TimedWalk h 0 7 z z),
      (∀ j ≤ W.word.length, ‖W.point j - γ (W.time j)‖ ≤ η) →
      (∀ j < W.word.length, W.time (j+1) - W.time j ≤ τ) → W.word ∉ concatA r := by
  obtain ⟨ε,hε,gap⟩ := observation_gap hc hn
  apply excludes_fine_walks_of_path_gap hε hE hK hfork
  rintro ⟨P⟩
  exact gap _ (observesWithin_crossings hT D hε.le P)

theorem missing_of_no_observations {r : ℕ} {γ : PlanePath} {T E K : ℝ}
    (hc : Continuous γ) (hl : γ 0 = γ 7) (hT : T ≤ 7) (hE : 0 < E) (hK : 0 ≤ K)
    (hfork : Fork r γ T E K) {D : Finset (Icc (0:ℝ) T)} (hn : ¬ HasObservations r γ D) :
    ∃ w ∈ MIX, w ∉ concatA r := by
  obtain ⟨η,hη,τ,hτ,excluded⟩ := excludes_fine_walks_of_no_observations hc hT hE hK hfork hn
  obtain ⟨z,W,close,mesh⟩ := digitization γ hc hl hη hτ (by positivity : 0 < η/100) le_rfl
  exact ⟨W.word,W.mem_mix_of_closed (by positivity),excluded W close mesh⟩

/-- The finite certificates exhaust all obstructions to a chain. Only this
converse uses compactness of the product over every real observation time. -/
theorem hasChain_iff_all_observations {r : ℕ} {γ : PlanePath} {T : ℝ} (hc : Continuous γ) :
    HasChain r γ T ↔ ∀ D : Finset (Icc (0:ℝ) T), HasObservations r γ D := by
  classical
  constructor
  · rintro ⟨S,hS⟩ D
    exact ⟨fun t => S t.val,fun t => by simp [hS.mass_eq],fun t => by simp [hS.balance],
      fun _ _ h => hS.nested h⟩
  intro hall
  let K (D : Finset (Icc (0:ℝ) T)) : Set (Slices r T) :=
    {S | ObservesWithin γ 0 (fun t : D => S t.val)}
  have closed (D) : IsClosed (K D) := (isClosed_observesWithin D hc).preimage
    (continuous_const.prodMk (continuous_pi fun t => continuous_apply t.val))
  have anti {D E} (h : D ⊆ E) : K E ⊆ K D := by
    rintro S ⟨hm,hb,hs⟩
    let emb (t : D) : E := ⟨t.val,h t.prop⟩
    exact ⟨fun t => hm (emb t),fun t => hb (emb t),fun t u htu => hs (emb t) (emb u) htu⟩
  have nonempty (D) : (K D).Nonempty := by
    obtain ⟨S,hS⟩ := hall D
    let blank : Layout 7 r := Layout.ofSpans (fun _ => (0,0)) (by simp) (by norm_num)
      (by simp [Span.Valid]) (by simp)
    let P (t : Icc (0:ℝ) T) := if h : t ∈ D then S ⟨t,h⟩ else blank
    have eqn : (fun t : D => P t.val) = S := funext fun t => by simp [P,t.prop]
    exact ⟨P,show ObservesWithin γ 0 _ from eqn.symm ▸ hS⟩
  obtain ⟨S,hS⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed K
    (fun D E => ⟨D ∪ E,anti Finset.subset_union_left,anti Finset.subset_union_right⟩)
    nonempty (fun D => (closed D).isCompact) closed
  have obs (D : Finset (Icc (0:ℝ) T)) : ObservesWithin γ 0 (fun t : D => S t.val) := mem_iInter.mp hS D
  refine ⟨S,fun t => ?_,fun t => ?_,fun {s t} hst => ?_⟩
  · exact sub_eq_zero.mp (abs_nonpos_iff.mp ((obs {t}).1 ⟨t,by simp⟩))
  · exact norm_le_zero_iff.mp ((obs {t}).2.1 ⟨t,by simp⟩)
  · exact (obs {s,t}).2.2 ⟨s,by simp⟩ ⟨t,by simp⟩ hst

private noncomputable def gridPoint {T : ℝ} (hT : 0 ≤ T) (n : ℕ) (i : Fin (2^n+1)) : Icc (0:ℝ) T :=
  ⟨i.val*(T/(2:ℝ)^n),by positivity,by
    have hi : (i.val:ℝ) ≤ (2:ℝ)^n := by exact_mod_cast Nat.le_of_lt_succ i.isLt
    calc (i.val:ℝ)*(T/2^n) ≤ 2^n*(T/2^n) := mul_le_mul_of_nonneg_right hi (by positivity)
         _ = T := by field_simp⟩

/-- Equally spaced observations at all dyadic fractions of the duration. -/
noncomputable def dyadicTimes {T : ℝ} (hT : 0 ≤ T) (n : ℕ) : Finset (Icc (0:ℝ) T) := by
  classical
  exact Finset.univ.image (gridPoint hT n)

/-- Rational duration gives rational times at every dyadic level. -/
theorem dyadicTimes_rational {T : ℝ} (hT : 0 ≤ T) (n : ℕ) (hr : ∃ u : ℚ, (u:ℝ) = T)
    {t : Icc (0:ℝ) T} (ht : t ∈ dyadicTimes hT n) : ∃ a : ℚ, (a:ℝ) = t.val := by
  obtain ⟨u,rfl⟩ := hr
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht
  exact ⟨i.val*(u/(2:ℚ)^n), by simp [gridPoint]⟩

theorem dyadicTimes_mono {T : ℝ} (hT : 0 ≤ T) : Monotone (dyadicTimes hT) := by
  classical
  apply monotone_nat_of_le_succ
  intro n t ht
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht
  let j : Fin (2^(n+1)+1) := ⟨2*i.val, by
    have hi := Nat.le_of_lt_succ i.isLt
    rw [pow_succ]; omega⟩
  apply Finset.mem_image.mpr ⟨j,Finset.mem_univ _,Subtype.ext ?_⟩
  change ((2*i.val:ℕ):ℝ)*(T/(2:ℝ)^(n+1)) = i.val*(T/(2:ℝ)^n)
  push_cast
  rw [pow_succ]
  ring

theorem HasObservations.restrict {r : ℕ} {T : ℝ} {γ : PlanePath}
    {D E : Finset (Icc (0:ℝ) T)} (h : HasObservations r γ E) (sub : D ⊆ E) :
    HasObservations r γ D := by
  obtain ⟨P,hm,hb,hs⟩ := h
  let emb (t : D) : E := ⟨t.val,sub t.prop⟩
  exact ⟨fun t => P (emb t),fun t => hm _,fun t => hb _,fun s t hst => hs (emb s) (emb t) hst⟩

/-- Round finitely many obstructed observations down to one dyadic grid.
Nesting is preserved and the rounding error enters only the mass constraint. -/
theorem exists_dyadic_of_infeasible_observations {r : ℕ} {γ : PlanePath} {T : ℝ}
    (hc : Continuous γ) (hT : 0 < T) {D : Finset (Icc (0:ℝ) T)} (hn : ¬ HasObservations r γ D) :
    ∃ n, ¬ HasObservations r γ (dyadicTimes hT.le n) := by
  classical
  obtain ⟨ε,hε,gap⟩ := observation_gap hc hn
  obtain ⟨n,hn⟩ : ∃ n : ℕ, (1/2:ℝ)^n < ε/T :=
    exists_pow_lt_of_lt_one (div_pos hε hT) (by norm_num)
  let d := T/(2:ℝ)^n
  have hd : 0 < d := div_pos hT (by positivity)
  have hsmall : d ≤ ε := by
    simpa [d,div_eq_mul_inv,mul_comm] using ((lt_div_iff₀ hT).mp hn).le
  have hwidth : (2:ℝ)^n*d = T := by dsimp [d]; field_simp
  let idx (t : Icc (0:ℝ) T) : Fin (2^n+1) :=
    ⟨⌊t.val/d⌋₊,Nat.lt_succ_of_le (Nat.floor_le_of_le (by
      push_cast; apply (div_le_iff₀ hd).mpr; simpa [hwidth] using t.prop.2))⟩
  let snap (t : Icc (0:ℝ) T) : dyadicTimes hT.le n :=
    ⟨gridPoint hT.le n (idx t),Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have coord (t : Icc (0:ℝ) T) : (snap t).val.val = (⌊t.val/d⌋₊:ℝ)*d := rfl
  have mono : Monotone snap := by
    intro s t hst
    change (snap s).val.val ≤ (snap t).val.val
    rw [coord,coord]
    apply mul_le_mul_of_nonneg_right _ hd.le
    exact_mod_cast Nat.floor_mono (div_le_div_of_nonneg_right (show s.val ≤ t.val from hst) hd.le)
  refine ⟨n,?_⟩
  rintro ⟨P,hm,hb,hs⟩
  apply gap (fun t => P (snap t.val))
  refine ⟨fun t => ?_,fun t => (hb _).trans hε.le,fun s t hst => hs _ _ (mono hst)⟩
  have eqm := sub_eq_zero.mp (abs_nonpos_iff.mp (hm (snap t.val)))
  rw [eqm,coord,sub_sub_sub_cancel_left]
  have low := (le_div_iff₀ hd).mp (Nat.floor_le (div_nonneg t.val.prop.1 hd.le))
  have high := (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one (t.val.val/d))
  rw [abs_of_nonneg (sub_nonneg.mpr low)]
  linarith

theorem FiniteObstruction.exists_dyadic {r : ℕ} {γ : PlanePath} {T : ℝ}
    (h : FiniteObstruction r γ T) (hc : Continuous γ) (hT : 0 < T) :
    ∃ n, ¬ HasObservations r γ (dyadicTimes hT.le n) := by
  obtain ⟨_,_,hn⟩ := h
  exact exists_dyadic_of_infeasible_observations hc hT hn

/-- Rounding an observation down to a coarser time preserves nesting. The
rounding error only affects the mass constraint, not the neutral displacement. -/
theorem hasChain_iff_dyadic_observations {r : ℕ} {γ : PlanePath} {T : ℝ}
    (hc : Continuous γ) (hT : 0 < T) :
    HasChain r γ T ↔ ∀ n, HasObservations r γ (dyadicTimes hT.le n) := by
  classical
  refine ⟨fun h n => (hasChain_iff_all_observations hc).mp h _, fun h => ?_⟩
  apply (hasChain_iff_all_observations hc).mpr
  intro D
  by_contra hn
  obtain ⟨n,hbad⟩ := exists_dyadic_of_infeasible_observations hc hT hn
  exact hbad (h n)

/-- An obstructed dyadic grid can be chosen finer than any prescribed level. -/
theorem exists_infeasible_refinement {r : ℕ} {γ : PlanePath} {T : ℝ}
    (hc : Continuous γ) (hT : 0 < T) (hn : ¬ HasChain r γ T) (n : ℕ) :
    ∃ m ≥ n, ¬ HasObservations r γ (dyadicTimes hT.le m) := by
  obtain ⟨k,hk⟩ := not_forall.mp (hn ∘ (hasChain_iff_dyadic_observations hc hT).mpr)
  exact ⟨max n k,le_max_left _ _,fun h => hk (h.restrict (dyadicTimes_mono hT.le (le_max_right _ _)))⟩

end WellNestedWordProblem.MCFG.FiniteRank
