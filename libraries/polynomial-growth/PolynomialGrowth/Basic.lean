/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
/- Adapted for Lean 4.34.1 from google-deepmind/formal-conjectures,
commit 3c015386985e74819d9e30929dda3ed181f2d08e. Imports and the
name of the finite-set cardinality limit use the pinned mathlib. -/
import Mathlib.Order.Filter.AtTopBot.Finset
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.GroupTheory.Finiteness
import Mathlib.Data.Set.Card
open Filter

namespace PolynomialGrowth

variable {G : Type*} [Group G]

/-- The `cayleyBall` is the ball of radius `n` in the Cayley graph of a group `G` with generating
set `S`. -/
def cayleyBall (S : Set G) (n : ℕ) : Set G :=
  {g : G | ∃ (l : List G), l.length ≤ n ∧ (∀ s ∈ l, s ∈ S ∨ s⁻¹ ∈ S) ∧ l.prod = g}

theorem cayleyBall_zero (S : Set G) :
    cayleyBall S 0 = {1} := by
  simp [cayleyBall]

lemma finite_cayleyBall {S : Set G} (hS : S.Finite) (n : ℕ) : (cayleyBall S n).Finite := by
  have hu : (S ∪ (·)⁻¹ '' S).Finite := hS.union (by simpa using hS.preimage inv_injective.injOn)
  have hf (m : ℕ) : {f : Fin m → G | ∀ i, f i ∈ S ∨ (f i)⁻¹ ∈ S}.Finite := by
    simpa using Set.Finite.pi' fun _ ↦ hu
  have : {l : List G | l.length ≤ n ∧ ∀ s ∈ l, s ∈ S ∨ s⁻¹ ∈ S}.Finite :=
    ((Set.finite_le_nat n).biUnion fun m _ ↦ (hf m).image List.ofFn).subset
      fun l ⟨hl, hlS⟩ ↦ Set.mem_biUnion hl ⟨fun i ↦ l[i], by aesop⟩
  exact (this.image List.prod).subset fun _ _ ↦ by aesop (add simp [cayleyBall])

/-- The `growthFunction` of a group `G` with respect to a set `S` counts the number of group
elements that can be reached by words of length at most `n` in `S`. -/
noncomputable def growthFunction (S : Set G) (n : ℕ) : ℕ :=
  (cayleyBall S n).ncard

theorem growthFunction_zero (S : Set G) :
    growthFunction S 0 = 1 := by
  simp [growthFunction, cayleyBall]

/-- The identity is always in the Cayley ball. -/
lemma one_mem_cayleyBall (S : Set G) (n : ℕ) :
    1 ∈ cayleyBall S n := by
  simp only [cayleyBall, Set.mem_ofPred_eq]
  use ∅
  simp

/-- The Cayley ball is monotonic in its radius. -/
lemma cayleyBall_monotone (S : Set G) {m n : ℕ} (h : m ≤ n) :
    cayleyBall S m ⊆ cayleyBall S n := by
  simp only [cayleyBall, Set.ofPred_subset_ofPred, forall_exists_index, and_imp]
  exact fun g l lLength LSubS lProdG ↦ ⟨l, by linarith, LSubS, lProdG⟩

/-- Closure property: if `g ∈ cayleyBall S m` and `h ∈ cayleyBall S n`, then
`g * h ∈ cayleyBall S (m + n)`. -/
lemma mul_mem_cayleyBall (S : Set G) {g h : G} {m n : ℕ}
    (hg : g ∈ cayleyBall S m) (hh : h ∈ cayleyBall S n) :
    g * h ∈ cayleyBall S (m + n) := by
  simp only [cayleyBall, Set.mem_ofPred_eq] at hg hh ⊢
  obtain ⟨lg, lgLength, lgSubS, lgProd⟩ := hg
  obtain ⟨lh, lhLength, lhSubS, lhProd⟩ := hh
  refine ⟨lg ++ lh, ?_, ?_, by simp [lhProd, lgProd]⟩
  · simp only [List.length_append]
    linarith
  · intro s sIn
    simp only [List.mem_append] at sIn
    cases sIn with
    | inl h => simp [lgSubS s h]
    | inr h => simp [lhSubS s h]

/-- If `g ∈ cayleyBall S n`, then `g⁻¹ ∈ cayleyBall S n`. -/
lemma inv_mem_cayleyBall (S : Set G) {g : G} {n : ℕ}
    (hg : g ∈ cayleyBall S n) :
    g⁻¹ ∈ cayleyBall S n := by
  simp only [cayleyBall, Set.mem_ofPred_eq] at hg ⊢
  obtain ⟨lg, lgLength, lgSubS, lgProd⟩ := hg
  refine ⟨lg.reverse.map (·⁻¹), by simp [lgLength], ?_,
    by simp [List.prod_inv_reverse, lgProd.symm]⟩
  intro s sIn
  simp only [List.map_reverse, List.mem_reverse, List.mem_map, inv_involutive,
    Function.Involutive.exists_mem_and_apply_eq_iff] at sIn
  have := lgSubS s⁻¹ sIn
  simp only [inv_inv] at this
  exact this.symm

lemma mem_cayleyBall_one_of_mem {S : Set G} {g : G} (hg : g ∈ S) : g ∈ cayleyBall S 1 :=
  ⟨[g], by simp_all⟩

lemma exists_mem_cayleyBall_of_closure_eq_top {S : Set G} (h : Subgroup.closure S = ⊤) (g : G) :
    ∃ n, g ∈ cayleyBall S n := by
  induction h ▸ Subgroup.mem_top g using Subgroup.closure_induction with
  | mem => exact ⟨1, mem_cayleyBall_one_of_mem ‹_›⟩
  | one => exact ⟨0, one_mem_cayleyBall ..⟩
  | mul _ _ _ _ hg₁ hg₂ =>
    obtain ⟨n₁, hn₁⟩ := hg₁
    obtain ⟨n₂, hn₂⟩ := hg₂
    exact ⟨n₁ + n₂, mul_mem_cayleyBall S hn₁ hn₂⟩
  | inv _ _ hg =>
    obtain ⟨n, hn⟩ := hg
    exact ⟨n, inv_mem_cayleyBall S hn⟩

/-- In an infinite group, the growth function with respect to a finite generating set is
unbounded. -/
theorem tendsto_growthFunction_atTop_atTop_of_infinite [Infinite G] {S : Set G} (hS : S.Finite)
    (h : Subgroup.closure S = ⊤) : atTop.Tendsto (growthFunction S) atTop := by
  delta growthFunction
  have (n : ℕ) : Fintype (cayleyBall S n) := (finite_cayleyBall hS n).fintype
  apply ((Filter.tendsto_card_atTop_atTop).comp (f := fun n ↦ (cayleyBall S n).toFinset) ?_).congr
    (by simp)
  apply tendsto_atTop_atTop_of_monotone fun _ _ ↦ by simpa using cayleyBall_monotone S
  intro A
  obtain rfl | hA := A.eq_empty_or_nonempty
  · aesop
  · choose n hn using fun (a : A) ↦ exists_mem_cayleyBall_of_closure_eq_top h a
    let N : ℕ := (Set.range n).toFinset.max' (by simp [hA])
    refine ⟨N, fun a ha ↦ ?_⟩
    simpa using cayleyBall_monotone S (Finset.le_max' _ _ (by aesop)) (hn ⟨a, ha⟩)

/-- A group has polynomial growth if there exists a finite generating set whose growth function is
bounded above by a polynomial. -/
def HasPolynomialGrowth (G : Type*) [Group G] : Prop :=
  ∃ (S : Set G), Set.Finite S ∧ Subgroup.closure S = ⊤ ∧
    ∃ (C : ℝ) (d : ℕ), C > 0 ∧
    ∀ n > 0, (growthFunction S n : ℝ) ≤ C * (n : ℝ) ^ d

/-- A group has superpolynomial growth if there exists a finite generating set whose growth
function eventually dominates every polynomial in the growth-function preorder, up to linearly
rescaling the radius. -/
def HasSuperPolynomialGrowth (G : Type*) [Group G] : Prop :=
  ∃ (S : Set G), Set.Finite S ∧ Subgroup.closure S = ⊤ ∧
    ∀ d : ℕ, ∃ C : ℕ, 0 < C ∧
      ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ d ≤ (growthFunction S (C * n) : ℝ)

end PolynomialGrowth
