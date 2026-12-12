import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Computability.Language
import Mathlib.Data.Fintype.Vector
import Mathlib.Data.Vector.Basic

/-! The definitions used to state the binary Cesàro-density results. -/

namespace CesaroCFL

open Finset Filter
open scoped BigOperators Topology
open Classical

variable {α : Type*}

noncomputable def countWords [Fintype α] (L : Language α) (n : ℕ) : ℕ :=
  (univ.filter (fun w : List.Vector α n => w.val ∈ L)).card

noncomputable def proportion [Fintype α] (L : Language α) (n : ℕ) : ℝ :=
  (countWords L n : ℝ) / (Fintype.card α : ℝ) ^ n

noncomputable def cesaroAverage (p : ℕ → ℝ) (N : ℕ) : ℝ :=
  (∑ n ∈ range N, p n) / N

noncomputable def cesaroMean [Fintype α] (L : Language α) : ℕ → ℝ :=
  cesaroAverage (proportion L)

/-- Each length from zero through `N - 1` has the same weight in the Cesàro mean. -/
def HasCesaroDensity [Fintype α] (L : Language α) : Prop :=
  ∃ d : ℝ, Tendsto (cesaroMean L) atTop (𝓝 d)

end CesaroCFL
