import KanazawaSalvati.RankThree.TimedWalk
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Algebra.Order.Floor.Ring

/-! A common letter clock for closed lattice approximants. In a sufficiently
short time cell both rounded coordinates change by at most one. Twelve letters
of mesh h/3 suffice for each of the nine possible displacements. -/

namespace WellNestedWordProblem.MCFG.RankThree
open Set

private def spelling (x y : ℤ) : WellNestedMCFG.Word Letter :=
  List.replicate (4+2*x-y).toNat 0 ++ List.replicate (4+2*y-x).toNat 1 ++
    List.replicate (4-x-y).toNat 2

private theorem spelling_spec {x y : ℤ} (hx : -1 ≤ x ∧ x ≤ 1) (hy : -1 ≤ y ∧ y ≤ 1) :
    (spelling x y).length = 12 ∧ value mixWeight (spelling x y) = (3*x,3*y) := by
  have a : 0 ≤ 4+2*x-y := by omega
  have b : 0 ≤ 4+2*y-x := by omega
  have c : 0 ≤ 4-x-y := by omega
  constructor
  · simp [spelling]; omega
  · rw [mix_value]
    simp [spelling,List.count_replicate,Int.toNat_of_nonneg a,Int.toNat_of_nonneg b,Int.toNat_of_nonneg c]
    omega

private noncomputable def roundAt (h : ℝ) (p : ℝ × ℝ) : ℤ × ℤ := (⌊p.1/h⌋,⌊p.2/h⌋)

private theorem floor_error {h : ℝ} (hh : 0 < h) (x : ℝ) :
    |h*(⌊x/h⌋:ℝ)-x| ≤ h := by
  have hl := (le_div_iff₀ hh).mp (Int.floor_le (x/h))
  have hu := (div_lt_iff₀ hh).mp (Int.lt_floor_add_one (x/h))
  exact abs_le.mpr ⟨by linarith,by linarith⟩

private theorem round_error {h : ℝ} (hh : 0 < h) (x : ℝ × ℝ) :
    ‖h • realPair (roundAt h x)-x‖ ≤ h := by
  exact max_le (floor_error hh x.1) (floor_error hh x.2)

private theorem floor_change {h x y : ℝ} (hh : 0 < h) (hxy : |x-y| ≤ h) :
    -1 ≤ ⌊x/h⌋-⌊y/h⌋ ∧ ⌊x/h⌋-⌊y/h⌋ ≤ 1 := by
  have bound {u v : ℝ} (hu : u-v ≤ h) : ⌊u/h⌋ ≤ ⌊v/h⌋+1 := by
    rw [← Int.floor_add_one]
    apply Int.floor_mono
    exact (div_le_iff₀ hh).mpr (by rw [add_mul,div_mul_cancel₀ _ hh.ne',one_mul]; linarith)
  have hb := abs_le.mp hxy
  have up := bound hb.2
  have down := bound (by linarith [hb.1] : y-x ≤ h)
  omega

/-- Repeat every letter on a finer mesh. Both the length and the displacement
in lattice units are multiplied by the same factor. -/
theorem replicated_length (s : ℕ) (w : WellNestedMCFG.Word Letter) :
    (w.flatMap (List.replicate s)).length = s*w.length := by
  induction w with
  | nil => simp
  | cons a w ih => simp [ih, Nat.mul_add, Nat.add_comm]

private theorem replicated_value (s : ℕ) (w : WellNestedMCFG.Word Letter) :
    value realWeight (w.flatMap (List.replicate s)) = (s:ℝ) • value realWeight w := by
  induction w with
  | nil => simp
  | cons a w ih =>
    simp only [List.flatMap_cons,value_append,ih,value_cons,smul_add]
    congr 1
    simp [value, Nat.cast_smul_eq_nsmul]

/-- Read a block at one fixed tick. -/
private noncomputable def runBlock {h a b tick : ℝ} (htick : 0 < tick) (p q : ℝ × ℝ)
    (w : WellNestedMCFG.Word Letter) (clock : a + w.length*tick = b) (hw : h • value realWeight w = q-p) :
    TimedWalk h a b p q where
  word := w
  time j := a+(j:ℝ)*tick
  point j := p+h • value realWeight (w.take j)
  time0 := by simp
  timeN := clock
  point0 := by simp
  pointN := by rw [List.take_length,hw]; abel
  timeStep j _ := by push_cast; linarith
  pointStep j hj := by rw [List.take_succ_eq_append_getElem hj,value_append,smul_add]; simp

private theorem glue_uniform {h a b c δ : ℝ} {x y z : ℝ × ℝ}
    (U : TimedWalk h a b x y) (V : TimedWalk h b c y z)
    (hU : ∀ j < U.word.length, U.time (j+1)-U.time j=δ)
    (hV : ∀ j < V.word.length, V.time (j+1)-V.time j=δ) :
    ∀ j < (U.glue V).word.length, (U.glue V).time (j+1)-(U.glue V).time j=δ := by
  intro j hj
  change TimedWalk.glueTime U V (j+1)-TimedWalk.glueTime U V j=δ
  change j < (U.word++V.word).length at hj
  by_cases h : j < U.word.length
  · simpa [TimedWalk.glueTime,h.le,Nat.succ_le_of_lt h] using hU j h
  · have hg := le_of_not_gt h
    rw [TimedWalk.glueTime_right U V hg,TimedWalk.glueTime_right U V (hg.trans (Nat.le_succ j)),
      show j+1-U.word.length = j-U.word.length+1 by omega]
    rw [List.length_append] at hj
    exact hV _ (by omega)

/-- One coarse word approximates the closed parametrized curve at every
positive letterwise subdivision, with space and time divided by its factor. -/
theorem uniform_stretch_digitization {γ : PlanePath} (hc : Continuous γ) (closed : γ 0 = γ 7)
    {η τ κ : ℝ} (hτ : 0 < τ) (hκ : 0 < κ) (budget : 18*κ ≤ η) :
    ∃ δ > 0, δ ≤ τ ∧ ∃ z : ℝ × ℝ, ∃ w : WellNestedMCFG.Word Letter, ∀ s : ℕ, 0 < s →
      ∃ W : TimedWalk (κ/s) 0 7 z z, W.word = w.flatMap (List.replicate s) ∧
        (∀ j ≤ W.word.length, ‖W.point j-γ (W.time j)‖ ≤ η) ∧
        ∀ j < W.word.length, W.time (j+1)-W.time j=δ/s := by
  let h := 3*κ
  have hh : 0 < h := by dsimp [h]; positivity
  obtain ⟨d,hd,modulus⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc : IsCompact (Icc (0:ℝ) 7)).uniformContinuousOn_of_continuous hc.continuousOn) h hh
  obtain ⟨n,hn⟩ := exists_nat_gt (7/min d τ)
  have pos : 0 < min d τ := lt_min hd hτ
  have hn' : 0 < (n:ℝ) := (div_pos (by norm_num : (0:ℝ)<7) pos).trans hn
  let Δ := 7/(n:ℝ)
  have step : 0 < Δ := div_pos (by norm_num) hn'
  have small : Δ < min d τ := (div_lt_iff₀ hn').mpr (by linarith [(div_lt_iff₀ pos).mp hn])
  let t (k : ℕ) := k*Δ
  let z (k : ℕ) := roundAt h (γ (t k))
  let v (k : ℕ) := h • realPair (z k)
  have ht0 : t 0 = 0 := by simp [t]
  have htN : t n = 7 := by dsimp [t,Δ]; field_simp
  have mono : StrictMono t := fun j k hjk => mul_lt_mul_of_pos_right (by exact_mod_cast hjk) step
  have dt k : t (k+1)-t k = Δ := by dsimp [t]; push_cast; ring
  have range (k : ℕ) (hk : k ≤ n) : t k ∈ Icc (0:ℝ) 7 :=
    ⟨ht0.symm.trans_le (mono.monotone (Nat.zero_le _)), (mono.monotone hk).trans_eq htN⟩
  have osc (k : ℕ) (hk : k < n) {s : ℝ} (hs : s ∈ Icc (t k) (t (k+1))) : ‖γ s-γ (t k)‖ ≤ h := by
    have dist_lt : dist s (t k) < d := by
      rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hs.1)]
      linarith [dt k,hs.2,small.trans_le (min_le_left _ _)]
    exact (modulus s ⟨(range k hk.le).1.trans hs.1,hs.2.trans (range _ hk).2⟩ (t k) (range k hk.le) dist_lt).le
  have build (k : ℕ) (hk : k ≤ n) :
      ∃ w : WellNestedMCFG.Word Letter, ∀ s : ℕ, 0 < s →
        ∃ U : TimedWalk (κ/s) (t 0) (t k) (v 0) (v k), U.word = w.flatMap (List.replicate s) ∧
          (∀ j ≤ U.word.length, ‖U.point j-γ (U.time j)‖ ≤ η) ∧
          ∀ j < U.word.length, U.time (j+1)-U.time j=Δ/12/s := by
    induction k with
    | zero =>
      refine ⟨[],fun s hs => ⟨.nil _ _ _,rfl,fun _ _ => (round_error hh _).trans ?_,
        fun j hj => False.elim (j.not_lt_zero hj)⟩⟩
      dsimp [h]; linarith
    | succ k ih =>
      have hk' : k < n := hk
      obtain ⟨w,previous⟩ := ih hk'.le
      let x := (z (k+1)).1-(z k).1
      let y := (z (k+1)).2-(z k).2
      have far := osc k hk' (right_mem_Icc.mpr (mono (Nat.lt_succ_self k)).le)
      have xlim : -1 ≤ x ∧ x ≤ 1 := floor_change hh ((le_max_left _ _).trans far)
      have ylim : -1 ≤ y ∧ y ≤ 1 := floor_change hh ((le_max_right _ _).trans far)
      obtain ⟨len,weight⟩ := spelling_spec xlim ylim
      have target : κ • value realWeight (spelling x y) = v (k+1)-v k := by
        rw [value_realWeight,weight]
        apply Prod.ext <;> simp [v,h,x,y,Prod.smul_def,realPair,Prod.sub_def] <;> ring
      refine ⟨w ++ spelling x y, fun s hs => ?_⟩
      obtain ⟨U,wordU,closeU,stepU⟩ := previous s hs
      let block := (spelling x y).flatMap (List.replicate s)
      have lengthBlock : block.length = s*12 := (replicated_length s _).trans (by rw [len])
      have hs' : (s:ℝ) ≠ 0 := by positivity
      have clock : t k + block.length*(Δ/12/s) = t (k+1) := by
        rw [lengthBlock]; push_cast; field_simp; linarith [dt k]
      have arrive : (κ/s) • value realWeight block = v (k+1)-v k := by
        rw [show value realWeight block = (s:ℝ) • value realWeight (spelling x y) from
          replicated_value s _,smul_smul,div_mul_cancel₀ _ hs',target]
      let V := runBlock (show 0 < Δ/12/s by positivity) _ _ block clock arrive
      refine ⟨U.glue V,?_,U.glue_preserves_close V closeU ?_,glue_uniform U V stepU ?_⟩
      · change U.word ++ block = _
        rw [wordU,List.flatMap_append]
      · intro j hj
        have travel : ‖V.point j-v k‖ ≤ κ*12 := by
          rw [V.prefix_positions hj,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
          calc (κ/s) * ‖value realWeight (V.word.take j)‖
                ≤ (κ/s) * V.word.length := by
                    gcongr
                    exact (value_norm_le _).trans (by exact_mod_cast (List.length_take_le j V.word).trans hj)
              _ = κ*12 := by change κ/s*block.length=_; rw [lengthBlock]; push_cast; field_simp
        have a := norm_sub_le_norm_sub_add_norm_sub (V.point j) (v k) (γ (V.time j))
        have b := norm_sub_le_norm_sub_add_norm_sub (v k) (γ (t k)) (γ (V.time j))
        rw [norm_sub_rev (γ (t k))] at b
        have err := round_error hh (γ (t k))
        change ‖v k-γ (t k)‖ ≤ h at err
        have c := osc k hk' (V.time_range hj)
        dsimp [h] at err c
        linarith
      · intro j _
        change (t k+((j+1:ℕ):ℝ)*(Δ/12/s))-(t k+j*(Δ/12/s))=Δ/12/s
        push_cast; ring
  have result := build n le_rfl
  have end_eq : v n = v 0 := by simp [v,z,htN,ht0,closed]
  rw [ht0,htN,end_eq] at result
  exact ⟨Δ/12,by positivity,by linarith [small.trans_le (min_le_right _ _)],_,result⟩

/-- The unrefined word already has a common clock and lies in MIX. -/
theorem uniform_digitization_at_scale {γ : PlanePath} (hc : Continuous γ) (closed : γ 0 = γ 7)
    {η τ κ : ℝ} (hτ : 0 < τ) (hκ : 0 < κ) (budget : 18*κ ≤ η) :
    ∃ δ > 0, δ ≤ τ ∧ ∃ z : ℝ × ℝ, ∃ W : TimedWalk κ 0 7 z z,
      W.word ∈ MIX ∧ (∀ j ≤ W.word.length, ‖W.point j-γ (W.time j)‖ ≤ η) ∧
      ∀ j < W.word.length, W.time (j+1)-W.time j=δ := by
  obtain ⟨δ,hδ,rate,z,w,subdivide⟩ := uniform_stretch_digitization hc closed hτ hκ budget
  have first := subdivide 1 (by decide)
  rw [show κ/(1:ℕ) = κ by norm_num] at first
  obtain ⟨W,_,near,tick⟩ := first
  exact ⟨δ,hδ,rate,z,W,W.mem_mix_of_closed hκ.ne',near,by simpa using tick⟩

/-- Equal-duration replacement for the existing digitization interface. -/
theorem digitization (γ : PlanePath) (hγ : Continuous γ) (hclosed : γ 0 = γ 7)
    {ε τ h : ℝ} (hε : 0 < ε) (hτ : 0 < τ) (hh : 0 < h) (hsmall : h ≤ ε/100) :
    ∃ p : ℝ × ℝ, ∃ W : TimedWalk h 0 7 p p,
      (∀ j ≤ W.word.length, ‖W.point j - γ (W.time j)‖ ≤ ε) ∧
      ∀ j < W.word.length, W.time (j+1) - W.time j ≤ τ := by
  obtain ⟨δ,_,rate,z,W,_,close,tick⟩ :=
    uniform_digitization_at_scale hγ hclosed hτ hh (by linarith only [hsmall,hε] : 18*h ≤ ε)
  exact ⟨z,W,close,fun j hj => (tick j hj).le.trans rate⟩

end WellNestedWordProblem.MCFG.RankThree
