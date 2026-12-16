import WellNestedWordProblem.AnnulusSplitting.TrackProperLine
import WellNestedWordProblem.AnnulusSplitting.TrackCollar
import WNProperIntersectionIndex

/-! The whole compact half-level has zero signed intersection with transverse loops,
and signed intersection one with a suitable proper line. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set WellNestedWordProblem.GraphEnds WNExternal.OpenAI.Polyhedron
open scoped Topology BigOperators

noncomputable section

variable {V G : Type} [Fintype V] [DecidableEq V] [Group G]
variable {K : AbstractSimplicialComplex V} (v : Voltage K G) (a : G)

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology

variable (S : Set (V × Geometry.Schreier.Vertex a))

def heightAlong (γ : C(ℝ, CosetCover v a)) (t : ℝ) : ℝ := height v a S (γ t)

theorem continuous_heightAlong (γ : C(ℝ, CosetCover v a)) :
    Continuous (heightAlong v a S γ) :=
  (continuous_height v a S).comp γ.continuous

/-- The signed count at all intersection parameters of a transverse loop
based in the complement of the half-level. -/
theorem signed_count_loop_eq_zero (γ : C(ℝ, CosetCover v a)) {l r : ℝ}
    (lr : l ≤ r) (loop : γ l = γ r) (off : γ l ∉ halfLevel v a S)
    (transverse : ∀ t ∈ Ioo l r, γ t ∈ halfLevel v a S →
      Geometry.LevelCrossing.TransverseAt (heightAlong v a S γ) (1/2) t) :
    ∃ hits : Finset ℝ, (∀ t, t ∈ hits ↔ t ∈ Ioo l r ∧ γ t ∈ halfLevel v a S) ∧
      (∑ t ∈ hits, Geometry.LevelCrossing.sign (heightAlong v a S γ) (1/2) t) = 0 := by
  have floop : heightAlong v a S γ l = heightAlong v a S γ r := congrArg (height v a S) loop
  have left : heightAlong v a S γ l ≠ 1/2 := off
  obtain ⟨hits, listed, count⟩ := Geometry.LevelCrossing.exists_signed_count_eq_index lr
    (continuous_heightAlong v a S γ) ⟨left, fun eq => left (floop.trans eq)⟩ transverse
  exact ⟨hits, listed, by simpa [Geometry.LevelCrossing.index, floop] using count⟩

/-- The loop may be given with any base parameter. A transverse periodic lift
admits a cut at a parameter off the half-level. -/
theorem signed_count_periodic_loop_eq_zero (γ : C(ℝ, CosetCover v a)) {p : ℝ}
    (pos : 0 < p) (periodic : Function.Periodic γ p)
    (transverse : ∀ t, γ t ∈ halfLevel v a S →
      Geometry.LevelCrossing.TransverseAt (heightAlong v a S γ) (1/2) t) :
    ∃ l : ℝ, γ l ∉ halfLevel v a S ∧
      ∃ hits : Finset ℝ, (∀ t, t ∈ hits ↔ t ∈ Ioo l (l+p) ∧ γ t ∈ halfLevel v a S) ∧
        (∑ t ∈ hits, Geometry.LevelCrossing.sign (heightAlong v a S γ) (1/2) t) = 0 :=
  Geometry.LevelCrossing.exists_signed_count_periodic_zero pos (continuous_heightAlong v a S γ)
    (fun t => congrArg (height v a S) (periodic t)) transverse

/-- The index is defined even if the proper line is given before putting it in general position. -/
theorem existsUnique_index_properLine (cut : FiniteCut (liftedGraph v a) S)
    (γ : C(ℝ, CosetCover v a)) (proper : IsProperMap γ) :
    ∃! n, Geometry.LevelCrossing.StableIndex (heightAlong v a S γ) (1/2) n :=
  Geometry.LevelCrossing.existsUnique_stableIndex (continuous_heightAlong v a S γ)
    (proper.isCompact_preimage (isCompact_halfLevel v a cut))

/-- A proper homotopy preserves the index of every slice. -/
theorem exists_common_index_properHomotopy (cut : FiniteCut (liftedGraph v a) S)
    (H : C(ℝ × unitInterval, CosetCover v a)) (proper : IsProperMap H) :
    ∃ n, ∀ s : unitInterval,
      Geometry.LevelCrossing.StableIndex (fun t => height v a S (H (t,s))) (1/2) n :=
  Geometry.LevelCrossing.exists_common_stableIndex ((continuous_height v a S).comp H.continuous)
    (proper.isCompact_preimage (isCompact_halfLevel v a cut)) (0 : unitInterval)

variable (line : ProperLine (liftedGraph v a))

theorem realizeLine_half_iff {i : ℤ} {t : ℝ} (ht : t ∈ Geometry.IntegerLine.cell i) :
    realizeLine v a line t ∈ halfLevel v a S ↔
      ¬ (line.atV i ∈ S ↔ line.atV (i+1) ∈ S) ∧ t = (i : ℝ)+1/2 := by
  change height v a S (realizeLine v a line t) = 1/2 ↔ _
  rw [height_realizeLine_on_cell v a line S ht, edge_half_iff]
  constructor <;> rintro ⟨different, midpoint⟩ <;> exact ⟨different, by linarith⟩

theorem realizeLine_transverseAt {t : ℝ} (hit : realizeLine v a line t ∈ halfLevel v a S) :
    Geometry.LevelCrossing.TransverseAt (heightAlong v a S (realizeLine v a line)) (1/2) t := by
  classical
  let i := ⌊t⌋
  have cell : t ∈ Geometry.IntegerLine.cell i := Geometry.IntegerLine.mem_floor_cell t
  obtain ⟨different, mid⟩ := (realizeLine_half_iff v a S line cell).mp hit
  have left : (i : ℝ) < t := by linarith
  have right : t < (i : ℝ)+1 := by linarith
  have onCell (s : ℝ) (hs : s ∈ Geometry.IntegerLine.cell i) :
      heightAlong v a S (realizeLine v a line) s =
        edgeValue S (line.atV i) (line.atV (i+1)) (s-(i : ℝ)) :=
    height_realizeLine_on_cell v a line S hs
  by_cases inside : line.atV i ∈ S
  · have outside : line.atV (i+1) ∉ S := fun h => different (iff_of_true inside h)
    refine Or.inr ⟨hit, (i : ℝ), left, (i : ℝ)+1, right, ?_, ?_⟩
    · intro s hs
      change (1/2 : ℝ) < heightAlong v a S (realizeLine v a line) s
      rw [onCell s ⟨hs.1.le, (hs.2.trans right).le⟩]
      have before := hs.2
      norm_num [edgeValue, cutValue, inside, outside]
      linarith
    · intro s hs
      change heightAlong v a S (realizeLine v a line) s < (1/2 : ℝ)
      rw [onCell s ⟨(left.trans hs.1).le, hs.2.le⟩]
      have after := hs.1
      norm_num [edgeValue, cutValue, inside, outside]
      linarith
  · have enter : line.atV (i+1) ∈ S := by
      by_contra outside
      exact different (iff_of_false inside outside)
    refine Or.inl ⟨hit, (i : ℝ), left, (i : ℝ)+1, right, ?_, ?_⟩
    · intro s hs
      change heightAlong v a S (realizeLine v a line) s < (1/2 : ℝ)
      rw [onCell s ⟨hs.1.le, (hs.2.trans right).le⟩]
      have before := hs.2
      norm_num [edgeValue, cutValue, inside, enter]
      linarith
    · intro s hs
      change (1/2 : ℝ) < heightAlong v a S (realizeLine v a line) s
      rw [onCell s ⟨(left.trans hs.1).le, hs.2.le⟩]
      have after := hs.1
      norm_num [edgeValue, cutValue, inside, enter]
      linarith

private theorem heightAlong_realizeLine_int (i : ℤ) :
    heightAlong v a S (realizeLine v a line) (i : ℝ) = (cutValue S (line.atV i) : ℝ) := by
  rw [heightAlong, realizeLine_int, height_at_vertex]

private theorem heightAlong_realizeLine_neg (outside : ∀ l : ℕ, line.atV (.negSucc l) ∉ S)
    {t : ℝ} (ht : t ≤ -1) : heightAlong v a S (realizeLine v a line) t = 0 := by
  have negative (j : ℤ) (hj : j < 0) : line.atV j ∉ S := by
    cases j with
    | ofNat n =>
      change (n : ℤ) < 0 at hj
      omega
    | negSucc n => exact outside n
  rcases lt_or_eq_of_le ht with strict | endpoint
  · let i := ⌊t⌋
    have bound : (i : ℝ) < -1 := (Int.floor_le t).trans_lt strict
    have lower : i < -1 := by exact_mod_cast bound
    rw [heightAlong, height_realizeLine_on_cell v a line S (Geometry.IntegerLine.mem_floor_cell t)]
    change edgeValue S (line.atV i) (line.atV (i+1)) (t-(i : ℝ)) = 0
    simp [edgeValue, cutValue, negative i (by omega), negative (i+1) (by omega)]
  · have eq : t = ((Int.negSucc 0 : ℤ) : ℝ) := by norm_num [endpoint]
    rw [eq, heightAlong_realizeLine_int]
    simp [cutValue, negative (-1) (by norm_num)]

private theorem heightAlong_realizeLine_pos {N : ℕ}
    (inside : ∀ n : ℕ, N ≤ n → line.atV (n : ℤ) ∈ S) {t : ℝ} (ht : (N : ℝ) ≤ t) :
    heightAlong v a S (realizeLine v a line) t = 1 := by
  have positive (j : ℤ) (hj : (N : ℤ) ≤ j) : line.atV j ∈ S := by
    cases j with
    | ofNat n =>
      change (N : ℤ) ≤ (n : ℤ) at hj
      exact inside n (by exact_mod_cast hj)
    | negSucc n => omega
  let i := ⌊t⌋
  have bound : (N : ℤ) ≤ i := Int.le_floor.mpr (by exact_mod_cast ht)
  rw [heightAlong, height_realizeLine_on_cell v a line S (Geometry.IntegerLine.mem_floor_cell t)]
  change edgeValue S (line.atV i) (line.atV (i+1)) (t-(i : ℝ)) = 1
  simp [edgeValue, cutValue, positive i bound, positive (i+1) (by omega)]

/-- The signed sum over every intersection of a proper line with the full half-level is one. -/
theorem exists_properLine_signed_count_one (cut : FiniteCut (liftedGraph v a) S)
    (connected : (liftedGraph v a).Preconnected) :
    ∃ γ : C(ℝ, CosetCover v a), IsProperMap γ ∧
      (∀ t, γ t ∈ halfLevel v a S → Geometry.LevelCrossing.TransverseAt (heightAlong v a S γ) (1/2) t) ∧
      ∃ hits : Finset ℝ, (∀ t, t ∈ hits ↔ γ t ∈ halfLevel v a S) ∧
        (∑ t ∈ hits, Geometry.LevelCrossing.sign (heightAlong v a S γ) (1/2) t) = 1 := by
  let _ := graphLocallyFinite v a
  obtain ⟨line, N, outside, inside⟩ := cut.exists_properLine_with_tails connected
  let γ := realizeLine v a line
  have neg {t : ℝ} (ht : t ≤ -1) : heightAlong v a S γ t = 0 :=
    heightAlong_realizeLine_neg v a S line outside ht
  have pos {t : ℝ} (ht : (N : ℝ) ≤ t) : heightAlong v a S γ t = 1 :=
    heightAlong_realizeLine_pos v a S line inside ht
  have bound : (-1 : ℝ) ≤ (N : ℝ) := by
    have nonnegative : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    linarith
  have stable : Geometry.LevelCrossing.StableIndex (heightAlong v a S γ) (1/2) 1 := by
    have stable := Geometry.LevelCrossing.stableIndex_of_avoids (level := 1/2) (continuous_heightAlong v a S γ) bound
      (fun t ht => by rw [neg ht]; norm_num) (fun t ht => by rw [pos ht]; norm_num)
    have one : Geometry.LevelCrossing.index (heightAlong v a S γ) (1/2) (-1) (N : ℝ) = 1 := by
      rw [Geometry.LevelCrossing.index, neg le_rfl, pos le_rfl]
      norm_num [Geometry.LevelCrossing.side]
    exact one ▸ stable
  have transverse t := realizeLine_transverseAt v a S line (t := t)
  exact ⟨γ, isProperMap_realizeLine v a line, transverse,
    Geometry.LevelCrossing.exists_signed_count_eq_stableIndex (continuous_heightAlong v a S γ) stable transverse⟩

/-- The finite half-level equipped with its oriented collar and signed intersection data. -/
structure EssentialHalfLevel : Prop where
  compact : IsCompact (halfLevel v a S)
  collar : ∃ c : cutInterior v a S ≃ₜ halfLevel v a S × Ioo (0 : ℝ) 1,
    IsOpen (cutInterior v a S) ∧
    (∀ p, ((c p).2 : ℝ) = height v a S p.val) ∧
    ∀ p : halfLevel v a S,
      (c.symm (p, ⟨1/2, by norm_num, by norm_num⟩)).val = p.val
  transverse_loop_zero : ∀ (γ : C(ℝ, CosetCover v a)) {l r : ℝ},
    l ≤ r → γ l = γ r → γ l ∉ halfLevel v a S →
    (∀ t ∈ Ioo l r, γ t ∈ halfLevel v a S →
      Geometry.LevelCrossing.TransverseAt (heightAlong v a S γ) (1/2) t) →
    ∃ hits : Finset ℝ, (∀ t, t ∈ hits ↔ t ∈ Ioo l r ∧ γ t ∈ halfLevel v a S) ∧
      (∑ t ∈ hits, Geometry.LevelCrossing.sign (heightAlong v a S γ) (1/2) t) = 0
  proper_line_one : ∃ γ : C(ℝ, CosetCover v a), IsProperMap γ ∧
    (∀ t, γ t ∈ halfLevel v a S → Geometry.LevelCrossing.TransverseAt (heightAlong v a S γ) (1/2) t) ∧
    ∃ hits : Finset ℝ, (∀ t, t ∈ hits ↔ γ t ∈ halfLevel v a S) ∧
      (∑ t ∈ hits, Geometry.LevelCrossing.sign (heightAlong v a S γ) (1/2) t) = 1

theorem essentialHalfLevel_of_finiteCut (cut : FiniteCut (liftedGraph v a) S)
    (connected : (liftedGraph v a).Preconnected) : EssentialHalfLevel v a S :=
  ⟨isCompact_halfLevel v a cut,
    ⟨cutCollar v a S, isOpen_cutInterior v a S, cutCollar_height v a S, cutCollar_center v a S⟩,
    fun γ _ _ => signed_count_loop_eq_zero v a S γ,
    exists_properLine_signed_count_one v a S cut connected⟩

end

end WellNestedWordProblem.AnnulusSplitting.Tracks
