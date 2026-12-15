import Marsh.MarkedNeutrality
import Marsh.RadialFork

/-!
# The light-side estimate for actual grid intervals and their complements

A retained support is a finite set of letter positions. Its mass is its
cardinality divided by the word length and its displacement is the sum of
its true radial edge chords. An interval that crosses the parameter cut is
lifted into `[0,2]` by adding one to both ends of the affected edges. The
same original positions index all sums, so no bound on component count enters.
-/
namespace Marsh.GridFork

open Set
open scoped BigOperators
open Marsh.ReturnRadial Marsh.EqualChordMass Marsh.RadialFork Marsh.MarkedNeutrality

noncomputable def mass (g : GridWord) (s : Finset ℕ) : ℝ := (s.card:ℝ)/g.size

noncomputable def value (g : GridWord) (γ : ℝ → Plane) (s : Finset ℕ) : Plane := ∑ i ∈ s, edge g γ i

theorem mass_nonneg (g : GridWord) (s : Finset ℕ) : 0 ≤ mass g s := div_nonneg (Nat.cast_nonneg _) g.size_pos.le

theorem mass_mono (g : GridWord) {s t : Finset ℕ} (hst : s ⊆ t) : mass g s ≤ mass g t :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hst)) g.size_pos.le

@[simp] theorem full_mass (g : GridWord) : mass g (Finset.range g.size) = 1 := by simp [mass, g.size_pos.ne']

theorem mass_split (g : GridWord) {s t : Finset ℕ} (h : s ⊆ t) : mass g (t \ s)+mass g s = mass g t := by
  unfold mass
  rw [← add_div, ← Nat.cast_add, Finset.card_sdiff_add_card_eq_card h]

theorem value_split (g : GridWord) (γ : ℝ → Plane) {s t : Finset ℕ} (h : s ⊆ t) :
    value g γ (t \ s) + value g γ s = value g γ t := Finset.sum_sdiff h

theorem time_step (g : GridWord) (i : ℕ) : g.time (i+1) - g.time i = 1/(g.size:ℝ) := by
  unfold GridWord.time
  push_cast
  ring

private theorem linear_indices {g : GridWord} {a b : ℕ} (hb : b ≤ g.size) : Finset.Ico a b ⊆ Finset.range g.size :=
  fun _ hi => Finset.mem_range.mpr ((Finset.mem_Ico.mp hi).2.trans_le hb)

private theorem segment_from_to (g : GridWord) (γ : ℝ → Plane) {a b : ℕ} (hab : a ≤ b) :
    value g γ (Finset.Ico a b) = γ (g.time b)-γ (g.time a) := by
  have h := edge_sum g γ a (b-a)
  rw [Nat.add_sub_of_le hab] at h
  simpa [value, MarkedNeutrality.segment, Nat.add_sub_of_le hab] using h

private theorem linear_mass (g : GridWord) {a b : ℕ} (h : a ≤ b) :
    mass g (Finset.Ico a b) = g.time b-g.time a := by simp [mass, GridWord.time, Nat.cast_sub h, sub_div]

/-- A linear lift of one positively oriented cyclic arc of grid positions. -/
structure Arc (g : GridWord) where
  indices : Finset ℕ
  below : indices ⊆ Finset.range g.size
  first : ℝ
  last : ℝ
  shift : ℕ → ℝ
  shift_cases : ∀ i, shift i = 0 ∨ shift i = 1
  lower : ∀ i ∈ indices, first ≤ g.time i+shift i
  upper : ∀ i ∈ indices, g.time (i+1)+shift i ≤ last
  length_eq : last-first = mass g indices
  chord_eq : ∀ γ : ℝ → Plane, Function.Periodic γ 1 → γ last-γ first = value g γ indices

namespace Arc

variable (g : GridWord)

/-- The interval of letters `[a,b)`. -/
noncomputable def linear (a b : ℕ) (hab : a ≤ b) (hb : b ≤ g.size) : Arc g where
  indices := Finset.Ico a b
  below := linear_indices hb
  first := g.time a
  last := g.time b
  shift _ := 0
  shift_cases _ := Or.inl rfl
  lower _ hi := by simpa using g.time_monotone (Finset.mem_Ico.mp hi).1
  upper _ hi := by simpa using g.time_monotone (Nat.succ_le_of_lt (Finset.mem_Ico.mp hi).2)
  length_eq := (linear_mass g hab).symm
  chord_eq γ _ := (segment_from_to g γ hab).symm

/-- The complementary interval from `b` through the cut to `a+1`. This also
treats a zero-length interval or a full interval without separate conventions. -/
noncomputable def complement (a b : ℕ) (hab : a ≤ b) (hb : b ≤ g.size) : Arc g where
  indices := Finset.range g.size \ Finset.Ico a b
  below := Finset.sdiff_subset
  first := g.time b
  last := g.time a+1
  shift i := if i < a then 1 else 0
  shift_cases _ := by split_ifs <;> simp
  lower i hi := by
    obtain ⟨hi, hnot⟩ := Finset.mem_sdiff.mp hi
    by_cases ha : i < a
    · rw [ite_eq_left ha]
      linarith [(g.time_mem hb).2, (g.time_mem (Finset.mem_range.mp hi).le).1]
    · rw [ite_eq_right ha, add_zero]
      exact g.time_monotone (le_of_not_gt fun hib => hnot (Finset.mem_Ico.mpr ⟨le_of_not_gt ha, hib⟩))
  upper i hi := by
    by_cases ha : i < a
    · rw [ite_eq_left ha]
      exact add_le_add (g.time_monotone ha) le_rfl
    · rw [ite_eq_right ha, add_zero]
      have ht := (g.time_mem (Nat.succ_le_of_lt (Finset.mem_range.mp (Finset.mem_sdiff.mp hi).1))).2
      linarith [(g.time_mem (hab.trans hb)).1]
  length_eq := by
    have h := mass_split g (linear_indices (a := a) hb)
    rw [full_mass, linear_mass g hab] at h
    linarith
  chord_eq γ hγ := by
    have h := value_split g γ (linear_indices (a := a) hb)
    have hu : value g γ (Finset.range g.size) = 0 := by
      have hfull := segment_from_to g γ (Nat.zero_le g.size)
      rw [Nat.Ico_zero_eq_range] at hfull
      have hγ0 := hγ 0
      simpa [GridWord.time, g.size_pos.ne', show γ 1 = γ 0 by simpa using hγ0] using hfull
    rw [hu, segment_from_to g γ hab] at h
    rw [hγ]
    have hh := eq_neg_of_add_eq_zero_left h
    rw [hh]
    abel

end Arc

/-- Fixed constants chosen before the curve or the grammar, once numerical
upper bounds on the radial and curve Lipschitz constants have been chosen. -/
structure Window (Q L : ℝ) where
  radius : ℝ
  time : ℝ
  tolerance : ℝ
  time_pos : 0 < time
  time_le : time ≤ 1/4
  tolerance_pos : 0 < tolerance
  angle : frequency*radius ≤ 1/2
  size : Q*radius ≤ 1/4
  small_radius : radius < 1/4
  cost : tolerance+L*time ≤ 2*radius

theorem exists_window {Q L : ℝ} (hQ : 0 ≤ Q) (hL : 0 ≤ L) : Nonempty (Window Q L) := by
  have hω : 0 < frequency := by dsimp [frequency]; positivity
  let ρ := min (1/8:ℝ) (min (1/(2*frequency)) (1/(4*(Q+1))))
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hρ₁ : ρ ≤ 1/8 := min_le_left ..
  have hρ₂ : ρ ≤ 1/(2*frequency) := (min_le_right ..).trans (min_le_left ..)
  have hρ₃ : ρ ≤ 1/(4*(Q+1)) := (min_le_right ..).trans (min_le_right ..)
  let T := min (1/4:ℝ) (ρ/(L+1))
  have hT : 0 < T := by dsimp [T]; positivity
  have hgain := (le_div_iff₀ (by positivity : 0 < 2*frequency)).mp hρ₂
  have hslope := (le_div_iff₀ (by positivity : 0 < 4*(Q+1))).mp hρ₃
  have htime := (le_div_iff₀ (by positivity : 0 < L+1)).mp (min_le_right (1/4:ℝ) (ρ/(L+1)))
  exact ⟨⟨ρ,T,ρ,hT,min_le_left ..,hρ,by nlinarith,by nlinarith,by linarith,by dsimp [T]; nlinarith⟩⟩

/-- The light intersection with an arc costs at most a constant times its
*actual* vector. The missing chord is bounded by the omitted grid edges. -/
theorem light_side (g : GridWord) (C : Finset ℕ) (hC : C ⊆ Finset.range g.size) (J : Arc g)
    {r : ℝ → ℝ} (positive : ∀ t, 1 ≤ r t) (period : Function.Periodic r 1)
    {Q L : ℝ} (hQ : 0 ≤ Q) (hL : 0 ≤ L) (W : Window Q L)
    (radial_lip : ∀ a ∈ Icc 0 1, ∀ b ∈ Icc 0 1, a ≤ b → |r b-r a| ≤ Q*(b-a))
    (curve_lip : ∀ a ∈ Icc 0 1, ∀ b ∈ Icc 0 1, a ≤ b → ‖radial frequency r b-radial frequency r a‖ ≤ L*(b-a))
    (near : 1-mass g C ≤ W.time) (light : mass g (C ∩ J.indices) ≤ 1/2)
    (small : ‖value g (radial frequency r) (C ∩ J.indices)‖ ≤ W.tolerance) :
    mass g (C ∩ J.indices) ≤ (8/frequency) * ‖value g (radial frequency r) (C ∩ J.indices)‖ := by
  classical
  let γ := radial frequency r
  let S := C ∩ J.indices
  let x (i : ℕ) := g.time i + J.shift i
  let y (i : ℕ) := g.time (i+1) + J.shift i
  have hperiod : Function.Periodic γ 1 := radial_periodic period
  have equal_shift {V : Type} (f : ℝ → V) (p : Function.Periodic f 1) (i : ℕ) (t : ℝ) :
      f (t+J.shift i) = f t := by
    rcases J.shift_cases i with h | h
    · simp [h]
    · simpa [h] using p t
  have hwidth (i : ℕ) : y i-x i = 1/(g.size:ℝ) := by dsimp [x,y]; rw [add_sub_add_right_eq_sub, time_step]
  have he (i : ℕ) : γ (y i) - γ (x i) = edge g γ i := by simp only [x,y,equal_shift γ hperiod,edge]
  have hlen : ∑ i ∈ S, (y i-x i) = mass g S := by simp [hwidth, mass, nsmul_eq_mul]; ring
  have hval : ∑ i ∈ S, (γ (y i)-γ (x i)) = value g γ S := Finset.sum_congr rfl fun i _ => he i
  have hSJ : S ⊆ J.indices := Finset.inter_subset_right
  have hmissSub : J.indices \ S ⊆ Finset.range g.size \ C := by
    intro i hi
    obtain ⟨hJ, hnS⟩ := Finset.mem_sdiff.mp hi
    exact Finset.mem_sdiff.mpr ⟨J.below hJ, fun hc => hnS (Finset.mem_inter.mpr ⟨hc,hJ⟩)⟩
  have hm := mass_split g hSJ
  have hf := mass_split g hC
  rw [full_mass] at hf
  have hmissing : mass g (J.indices \ S) ≤ W.time := by linarith [mass_mono g hmissSub]
  have hint (i : ℕ) (hi : i ∈ J.indices) : g.time i ∈ Icc 0 1 ∧ g.time (i+1) ∈ Icc 0 1 := by
    have hi' := Finset.mem_range.mp (J.below hi)
    exact ⟨g.time_mem hi'.le, g.time_mem hi'⟩
  have hdef : ‖γ J.last-γ J.first-value g γ S‖ ≤ L*W.time := by
    rw [J.chord_eq γ hperiod, ← value_split g γ hSJ, add_sub_cancel_right]
    have hbounds (i : ℕ) (hi : i ∈ J.indices \ S) : ‖edge g γ i‖ ≤ L/g.size := by
      have hb := hint i (Finset.mem_sdiff.mp hi).1
      simpa only [edge, γ, time_step, mul_one_div] using curve_lip _ hb.1 _ hb.2 (g.time_monotone (Nat.le_succ _))
    calc
      ‖value g γ (J.indices \ S)‖ ≤ ∑ i ∈ J.indices \ S, ‖edge g γ i‖ := norm_sum_le ..
      _ ≤ ∑ _i ∈ J.indices \ S, L/g.size := Finset.sum_le_sum hbounds
      _ = L*mass g (J.indices \ S) := by simp [mass,nsmul_eq_mul]; ring
      _ ≤ L*W.time := mul_le_mul_of_nonneg_left hmissing hL
  have inside (i : ℕ) (hi : i ∈ S) : J.first ≤ x i ∧ x i ≤ y i ∧ y i ≤ J.last :=
    ⟨J.lower i (hSJ hi), add_le_add (g.time_monotone (Nat.le_succ _)) le_rfl, J.upper i (hSJ hi)⟩
  have hrl (i : ℕ) (hi : i ∈ S) : |r (y i)-r (x i)| ≤ Q*(y i-x i) := by
    have hb := hint i (hSJ hi)
    simpa only [x,y,equal_shift r period,add_sub_add_right_eq_sub] using
      radial_lip _ hb.1 _ hb.2 (g.time_monotone (Nat.le_succ _))
  have hside := light_fork S x y positive period hQ W.angle W.size W.small_radius W.time_le W.cost
    (by linarith [J.length_eq, mass_nonneg g J.indices]) inside hrl
    (by rw [hlen,J.length_eq]; linarith) (by rwa [hlen]) (by rwa [hval]) (by rwa [hval])
  rw [hlen,hval] at hside
  have hω : 0 < frequency := by dsimp [frequency]; positivity
  calc
    mass g S ≤ (8*‖value g γ S‖)/frequency := (le_div_iff₀ hω).mpr (by linarith)
    _ = _ := by ring

/-- The two estimates used by ordinary forks and by every long return of a
push. The light interval is small itself. When that interval is heavy, its
complement has chord at most `2η` by subtracting its chord from the parent's. -/
theorem interval_or_complement (g : GridWord) (C : Finset ℕ) (hC : C ⊆ Finset.range g.size)
    (a b : ℕ) (hab : a ≤ b) (hb : b ≤ g.size)
    {r : ℝ → ℝ} (positive : ∀ t, 1 ≤ r t) (period : Function.Periodic r 1)
    {Q L : ℝ} (hQ : 0 ≤ Q) (hL : 0 ≤ L) (W : Window Q L)
    (radial_lip : ∀ a ∈ Icc 0 1, ∀ b ∈ Icc 0 1, a ≤ b → |r b-r a| ≤ Q*(b-a))
    (curve_lip : ∀ a ∈ Icc 0 1, ∀ b ∈ Icc 0 1, a ≤ b → ‖radial frequency r b-radial frequency r a‖ ≤ L*(b-a))
    (near : 1-mass g C ≤ W.time) {η : ℝ} (cutoff : 2*η ≤ W.tolerance)
    (parent_neutral : ‖value g (radial frequency r) C‖ ≤ η)
    (return_neutral : ‖value g (radial frequency r) (C ∩ Finset.Ico a b)‖ ≤ η) :
    (mass g (C ∩ Finset.Ico a b) ≤ mass g C/2 → mass g (C ∩ Finset.Ico a b) ≤ (8/frequency)*η) ∧
    (mass g C/2 < mass g (C ∩ Finset.Ico a b) → mass g C - mass g (C ∩ Finset.Ico a b) ≤ (8/frequency)*(2*η)) := by
  classical
  let J := Finset.Ico a b
  let S := C ∩ J
  let D := C \ S
  let γ := radial frequency r
  have hS : S ⊆ C := Finset.inter_subset_left
  have hwhole : mass g C ≤ 1 := (mass_mono g hC).trans_eq (full_mass g)
  have hη : 0 ≤ η := (norm_nonneg _).trans parent_neutral
  have hK : 0 ≤ 8/frequency := by dsimp [frequency]; positivity
  have hmass : mass g D+mass g S=mass g C := mass_split g hS
  have hval : value g γ D = value g γ C-value g γ S := eq_sub_of_add_eq (value_split g γ hS)
  have hcomp : C ∩ (Arc.complement g a b hab hb).indices = D := by
    ext i
    simp only [Arc.complement,D,S,J,Finset.mem_inter,Finset.mem_sdiff]
    have hsub : i ∈ C → i ∈ Finset.range g.size := fun hi => hC hi
    tauto
  have hsmall : ‖value g γ D‖ ≤ 2*η := by
    rw [hval]
    exact (norm_sub_le ..).trans (by linarith only [parent_neutral, return_neutral] : ‖value g γ C‖+‖value g γ S‖≤2*η)
  constructor
  · intro hm
    have h := light_side g C hC (Arc.linear g a b hab hb) positive period hQ hL W radial_lip curve_lip near
      (by change mass g S ≤ 1/2; linarith) (return_neutral.trans (by linarith))
    exact h.trans (mul_le_mul_of_nonneg_left return_neutral hK)
  · intro hm
    have hlight : mass g D ≤ 1/2 := by change mass g C/2 < mass g S at hm; linarith
    have h := light_side g C hC (Arc.complement g a b hab hb) positive period hQ hL W radial_lip curve_lip near
      (hcomp ▸ hlight) (hcomp ▸ hsmall.trans cutoff)
    rw [hcomp] at h
    have hu := h.trans (mul_le_mul_of_nonneg_left hsmall hK)
    change mass g C - mass g S ≤ _
    linarith

#print axioms Arc.complement
#print axioms exists_window
#print axioms light_side
#print axioms interval_or_complement

end Marsh.GridFork
