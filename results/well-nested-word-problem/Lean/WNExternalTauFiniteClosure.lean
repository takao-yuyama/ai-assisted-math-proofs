/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache-2.0. See licenses/LICENSE-TauCeti.
Authors: The Tau Ceti contributors

Extracted from TauCeti/GroupTheory/Finiteness.lean at
2843bb3f0450e701334fe1dddc734c847d207883. The namespace and imports are
local to this project. Only the multiplicative statement is included.
-/
import Mathlib.GroupTheory.Finiteness

namespace WNExternal.TauCeti

/-- A finitely generated subgroup of a closure lies in the closure of a
finite subset of the original generating set. -/
theorem exists_finite_subset_le_closure {G : Type*} [Group G] {H : Subgroup G}
    (hH : H.FG) {S : Set G} (hS : H ≤ Subgroup.closure S) :
    ∃ T ⊆ S, T.Finite ∧ H ≤ Subgroup.closure T := by
  have key (g : G) (hg : g ∈ Subgroup.closure S) :
      ∃ T ⊆ S, T.Finite ∧ g ∈ Subgroup.closure T := by
    induction hg using Subgroup.closure_induction with
    | mem x hx => exact ⟨{x}, Set.singleton_subset_iff.mpr hx, Set.finite_singleton x,
        Subgroup.subset_closure rfl⟩
    | one => exact ⟨∅, Set.empty_subset S, Set.finite_empty, one_mem _⟩
    | mul x y _ _ hx hy =>
      obtain ⟨T₁, hT₁, hf₁, hx⟩ := hx
      obtain ⟨T₂, hT₂, hf₂, hy⟩ := hy
      exact ⟨T₁ ∪ T₂, Set.union_subset hT₁ hT₂, hf₁.union hf₂,
        mul_mem (Subgroup.closure_mono Set.subset_union_left hx)
          (Subgroup.closure_mono Set.subset_union_right hy)⟩
    | inv x _ hx =>
      obtain ⟨T, hT, hf, hx⟩ := hx
      exact ⟨T, hT, hf, inv_mem hx⟩
  obtain ⟨A, rfl, hA⟩ := (Subgroup.fg_iff _).mp hH
  choose! T hTS hTf hT using fun a (ha : a ∈ A) => key a (hS (Subgroup.subset_closure ha))
  exact ⟨⋃ a ∈ A, T a, Set.iUnion₂_subset hTS, hA.biUnion hTf, Subgroup.closure_le _ |>.mpr
    fun a ha => Subgroup.closure_mono (Set.subset_biUnion_of_mem ha) (hT a ha)⟩

end WNExternal.TauCeti
