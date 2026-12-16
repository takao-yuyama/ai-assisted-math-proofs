import KanazawaSalvati.RankThree.Positions
import KanazawaSalvati.RankThree.InitialChain
import Mathlib.Analysis.Normed.Group.Basic

/-!
Timed walks on the three-letter lattice. Positive time intervals are
attached to actual letter positions. The lattice mesh is a spatial scale.
-/

namespace WellNestedWordProblem.MCFG.RankThree

open Set BigOperators

noncomputable def realPair : (ℤ × ℤ) →+ (ℝ × ℝ) where
  toFun p := (p.1,p.2)
  map_zero' := by simp
  map_add' _ _ := by simp [Prod.add_def]

noncomputable def realWeight (a : Letter) : ℝ × ℝ := realPair (mixWeight a)

@[simp] theorem value_realWeight (w : WellNestedMCFG.Word Letter) :
    value realWeight w = realPair (value mixWeight w) := by
  unfold value realWeight
  rw [map_list_sum, List.map_map]
  rfl

theorem realPair_injective : Function.Injective realPair := by
  intro x y h
  apply Prod.ext
  · have hx := congrArg Prod.fst h
    change (x.1 : ℝ) = y.1 at hx
    exact_mod_cast hx
  · have hy := congrArg Prod.snd h
    change (x.2 : ℝ) = y.2 at hy
    exact_mod_cast hy

theorem realWeight_norm (a : Letter) : ‖realWeight a‖ = 1 := by
  fin_cases a <;> norm_num [realWeight,realPair,mixWeight,Prod.norm_def,Real.norm_eq_abs]

theorem value_norm_le (w : WellNestedMCFG.Word Letter) : ‖value realWeight w‖ ≤ (w.length : ℝ) := by
  induction w with
  | nil => simp
  | cons x w ih =>
    rw [value_cons]
    have h := norm_add_le (realWeight x) (value realWeight w)
    rw [realWeight_norm] at h
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
    linarith

structure TimedWalk (h a b : ℝ) (x y : ℝ × ℝ) where
  word : WellNestedMCFG.Word Letter
  time : ℕ → ℝ
  point : ℕ → ℝ × ℝ
  time0 : time 0 = a
  timeN : time word.length = b
  point0 : point 0 = x
  pointN : point word.length = y
  timeStep : ∀ i < word.length, time i < time (i+1)
  pointStep : ∀ i (hi : i < word.length),
    point (i+1) - point i = h • realWeight word[i]

namespace TimedWalk

variable {h a b c : ℝ} {x y z : ℝ × ℝ}

theorem time_mono (W : TimedWalk h a b x y) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ W.word.length) :
    W.time i ≤ W.time j := by
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst i
    exact le_rfl
  | succ j ih =>
    rcases eq_or_lt_of_le hij with rfl | hlt
    · rfl
    · exact (ih (Nat.le_of_lt_succ hlt) (by omega)).trans (W.timeStep j (by omega)).le

theorem time_range (W : TimedWalk h a b x y) {i : ℕ} (hi : i ≤ W.word.length) :
    W.time i ∈ Icc a b := by
  constructor
  · exact W.time0.symm.trans_le (W.time_mono (Nat.zero_le _) hi)
  · exact (W.time_mono hi le_rfl).trans_eq W.timeN

theorem time_strict (W : TimedWalk h a b x y) :
    StrictMonoOn W.time (Icc 0 W.word.length) := by
  intro i hi j hj hij
  exact (W.timeStep i (hij.trans_le hj.2)).trans_le (W.time_mono (Nat.succ_le_of_lt hij) hj.2)

def grid (W : TimedWalk h 0 7 x y) : TimeGrid W.word.length :=
  ⟨W.time,W.time_strict,W.time0,W.timeN⟩

def nil (h t : ℝ) (x : ℝ × ℝ) : TimedWalk h t t x x where
  word := []
  time := fun _ => t
  point := fun _ => x
  time0 := rfl
  timeN := rfl
  point0 := rfl
  pointN := rfl
  timeStep := fun _ hi => False.elim (Nat.not_lt_zero _ hi)
  pointStep := fun _ hi => False.elim (Nat.not_lt_zero _ hi)

def glueTime (W : TimedWalk h a b x y) (V : TimedWalk h b c y z) (i : ℕ) : ℝ :=
  if i ≤ W.word.length then W.time i else V.time (i-W.word.length)

def gluePoint (W : TimedWalk h a b x y) (V : TimedWalk h b c y z) (i : ℕ) : ℝ × ℝ :=
  if i ≤ W.word.length then W.point i else V.point (i-W.word.length)

theorem glueTime_right (W : TimedWalk h a b x y) (V : TimedWalk h b c y z)
    {i : ℕ} (hi : W.word.length ≤ i) : glueTime W V i = V.time (i-W.word.length) := by
  rcases eq_or_lt_of_le hi with he | ht
  · simp [← he,glueTime,W.timeN,V.time0]
  · simp [glueTime,not_le_of_gt ht]

theorem gluePoint_right (W : TimedWalk h a b x y) (V : TimedWalk h b c y z)
    {i : ℕ} (hi : W.word.length ≤ i) : gluePoint W V i = V.point (i-W.word.length) := by
  rcases eq_or_lt_of_le hi with he | ht
  · simp [← he,gluePoint,W.pointN,V.point0]
  · simp [gluePoint,not_le_of_gt ht]

def glue (W : TimedWalk h a b x y) (V : TimedWalk h b c y z) : TimedWalk h a c x z where
  word := W.word ++ V.word
  time := glueTime W V
  point := gluePoint W V
  time0 := by simp [glueTime,W.time0]
  timeN := by simp [List.length_append,glueTime_right W V (Nat.le_add_right _ _),V.timeN]
  point0 := by simp [gluePoint,W.point0]
  pointN := by simp [List.length_append,gluePoint_right W V (Nat.le_add_right _ _),V.pointN]
  timeStep i hi := by
    simp only [List.length_append] at hi
    by_cases H : i < W.word.length
    · simpa [glueTime,H.le,Nat.succ_le_of_lt H] using W.timeStep i H
    · have hl := le_of_not_gt H
      rw [glueTime_right W V hl,glueTime_right W V (hl.trans (Nat.le_succ i))]
      rw [show i+1-W.word.length = i-W.word.length+1 by omega]
      exact V.timeStep _ (by omega)
  pointStep i hi := by
    have hi' := hi
    simp only [List.length_append] at hi'
    by_cases H : i < W.word.length
    · simpa [gluePoint,H.le,Nat.succ_le_of_lt H,List.getElem_append_left H] using W.pointStep i H
    · have hl := le_of_not_gt H
      rw [gluePoint_right W V hl,gluePoint_right W V (hl.trans (Nat.le_succ i))]
      rw [show i+1-W.word.length = i-W.word.length+1 by omega,List.getElem_append_right hl]
      exact V.pointStep _ (by omega)

theorem glue_preserves_close (W : TimedWalk h a b x y) (V : TimedWalk h b c y z)
    {γ : PlanePath} {ε : ℝ} (hW : ∀ i ≤ W.word.length, ‖W.point i - γ (W.time i)‖ ≤ ε)
    (hV : ∀ i ≤ V.word.length, ‖V.point i - γ (V.time i)‖ ≤ ε) :
    ∀ i ≤ (W.glue V).word.length, ‖(W.glue V).point i - γ ((W.glue V).time i)‖ ≤ ε := by
  intro i hi
  change i ≤ (W.word ++ V.word).length at hi
  change ‖gluePoint W V i - γ (glueTime W V i)‖ ≤ ε
  by_cases h : i ≤ W.word.length
  · simpa [gluePoint,glueTime,h] using hW i h
  · rw [gluePoint_right W V (le_of_not_ge h),glueTime_right W V (le_of_not_ge h)]
    simp only [List.length_append] at hi
    exact hV _ (by omega)

theorem glue_preserves_step (W : TimedWalk h a b x y) (V : TimedWalk h b c y z)
    {ε : ℝ} (hW : ∀ i < W.word.length, W.time (i+1) - W.time i ≤ ε)
    (hV : ∀ i < V.word.length, V.time (i+1) - V.time i ≤ ε) :
    ∀ i < (W.glue V).word.length, (W.glue V).time (i+1) - (W.glue V).time i ≤ ε := by
  intro i hi
  change i < (W.word ++ V.word).length at hi
  change glueTime W V (i+1) - glueTime W V i ≤ ε
  by_cases h : i < W.word.length
  · simpa [glueTime,h.le,Nat.succ_le_of_lt h] using hW i h
  · have hg : W.word.length ≤ i := le_of_not_gt h
    rw [glueTime_right W V hg,glueTime_right W V (hg.trans (Nat.le_succ i))]
    rw [show i+1-W.word.length = i-W.word.length+1 by omega]
    simp only [List.length_append] at hi
    exact hV _ (by omega)

theorem prefix_positions (W : TimedWalk h a b x y) {i : ℕ} (hi : i ≤ W.word.length) :
    W.point i = x + h • value realWeight (W.word.take i) := by
  induction i with
  | zero => simp [W.point0]
  | succ i ih =>
    rw [List.take_succ_eq_append_getElem (by omega), value_append, smul_add,
      ← add_assoc, ← ih (by omega)]
    have hstep := W.pointStep i (by omega : i < W.word.length)
    simpa using eq_add_of_sub_eq' hstep

theorem mem_mix_of_closed (W : TimedWalk h a b x x) (hh : h ≠ 0) : W.word ∈ MIX := by
  have h0 := W.prefix_positions (le_refl W.word.length)
  rw [W.pointN,List.take_length] at h0
  have he' : h • value realWeight W.word = 0 := add_left_cancel
    (show x + h • value realWeight W.word = x + 0 by simpa using h0.symm)
  have hv : value realWeight W.word = 0 := (smul_eq_zero.mp he').resolve_left hh
  rw [value_realWeight] at hv
  have he := realPair_injective (hv.trans realPair.map_zero.symm)
  rw [← mix_kernel]
  exact he

end TimedWalk

end WellNestedWordProblem.MCFG.RankThree
