import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Topology.Order.AtTopBotIxx
import Mathlib.Topology.UnitInterval
import Mathlib.Tactic.Linarith

/-! Continuous gluing of successive unit segments indexed by the integers. -/

namespace WellNestedWordProblem.Geometry.IntegerLine

open Filter Set
open scoped Topology

variable {X : Type*} [TopologicalSpace X]

def cell (i : ℤ) : Set ℝ := Icc (i : ℝ) ((i : ℝ) + 1)

def parameter (i : ℤ) (t : ℝ) (ht : t ∈ cell i) : unitInterval :=
  ⟨t - (i : ℝ), sub_nonneg.mpr ht.1, by
    have upper := ht.2
    change t ≤ (i : ℝ) + 1 at upper
    linarith⟩

theorem mem_floor_cell (t : ℝ) : t ∈ cell ⌊t⌋ :=
  ⟨Int.floor_le t, (Int.lt_floor_add_one t).le⟩

private noncomputable def glued (segments : ℤ → C(unitInterval, X)) (t : ℝ) : X :=
  segments ⌊t⌋ (parameter ⌊t⌋ t (mem_floor_cell t))

private theorem glued_on_floor (segments : ℤ → C(unitInterval, X)) {t : ℝ} {i : ℤ}
    (floor : ⌊t⌋ = i) (ht : t ∈ cell i) :
    glued segments t = segments i (parameter i t ht) := by
  subst i
  rfl

private theorem glued_int (segments : ℤ → C(unitInterval, X)) (i : ℤ) :
    glued segments (i : ℝ) = segments i 0 := by
  rw [glued_on_floor segments (Int.floor_intCast i) (mem_Icc.mpr ⟨le_rfl, by linarith⟩)]
  apply congrArg (segments i)
  apply Subtype.ext
  exact sub_self (i : ℝ)

private theorem glued_on_cell (segments : ℤ → C(unitInterval, X))
    (matching : ∀ i, segments i 1 = segments (i+1) 0) (i : ℤ) {t : ℝ} (ht : t ∈ cell i) :
    glued segments t = segments i (parameter i t ht) := by
  rcases lt_or_eq_of_le ht.2 with interior | endpoint
  · exact glued_on_floor segments (Int.floor_eq_iff.mpr ⟨ht.1, interior⟩) ht
  have next : t = ((i+1 : ℤ) : ℝ) := by simpa only [Int.cast_add, Int.cast_one] using endpoint
  calc
    glued segments t = segments (i+1) 0 := next ▸ glued_int segments (i+1)
    _ = segments i 1 := (matching i).symm
    _ = segments i (parameter i t ht) := by
      apply congrArg (segments i)
      apply Subtype.ext
      change (1 : ℝ) = t - (i : ℝ)
      linarith

private theorem locallyFinite_cell : LocallyFinite cell := by
  apply locallyFinite_Icc_of_tendsto tendsto_intCast_atTop_atTop
  refine tendsto_atBot.mpr fun b => ?_
  filter_upwards [eventually_le_atBot (⌊b - 1⌋ : ℤ)] with i hi
  have lower : (i : ℝ) ≤ (⌊b - 1⌋ : ℤ) := by exact_mod_cast hi
  linarith [Int.floor_le (b - 1)]

/-- Glue the segments on all closed unit cells, using the endpoint compatibility at integers. -/
noncomputable def glue (segments : ℤ → C(unitInterval, X))
    (matching : ∀ i, segments i 1 = segments (i+1) 0) : C(ℝ, X) where
  toFun := glued segments
  continuous_toFun := by
    refine locallyFinite_cell.continuous (eq_univ_iff_forall.mpr fun t =>
      mem_iUnion.mpr ⟨⌊t⌋, mem_floor_cell t⟩) (fun _ => isClosed_Icc) ?_
    intro i
    have hparam : Continuous (fun t : cell i => parameter i t t.property) :=
      (continuous_subtype_val.sub continuous_const).subtype_mk _
    rw [continuousOn_iff_continuous_domRestrict]
    convert (segments i).continuous.comp hparam using 1
    funext t
    exact glued_on_cell segments matching i t.property

theorem glue_on_cell (segments : ℤ → C(unitInterval, X))
    (matching : ∀ i, segments i 1 = segments (i+1) 0) (i : ℤ) {t : ℝ} (ht : t ∈ cell i) :
    glue segments matching t = segments i (parameter i t ht) :=
  glued_on_cell segments matching i ht

theorem glue_int (segments : ℤ → C(unitInterval, X))
    (matching : ∀ i, segments i 1 = segments (i+1) 0) (i : ℤ) :
    glue segments matching (i : ℝ) = segments i 0 :=
  glued_int segments i

end WellNestedWordProblem.Geometry.IntegerLine
