import WellNestedWordProblem.RelativeSurfaceMaps.FreePairFamily

/-! In a clean normal cover, take one copy of the subgroup for each
elevation and omit that elevation from its own copy. This lowers each
peripheral degree by one and keeps the rank of all the copies. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.Relative

open WellNestedWordProblem.GraphPair.Whitehead WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Seam
open scoped BigOperators

noncomputable section

variable {J H B : Type} [Group H] (rim : J → H) (chart : FreeGroup B ≃* H)

private def omitOne (leave : J) :
    Hom rim (fun j : {j : J // j ≠ leave} => chart.symm (rim j.val)) where
  hom := chart.toMonoidHom
  faithful := chart.injective
  port := Subtype.val
  degree _ := 1
  positive _ := Nat.one_pos
  sign _ := true
  turn _ := 1
  reads j := by simp [signed]
  essential i j x eq hit := by
    obtain rfl : i = j := Subtype.ext eq
    obtain ⟨k,hk⟩ := hit
    change (rim i.val) ^ k = 1⁻¹ * chart x * 1 at hk
    refine ⟨rfl,k,chart.injective ?_⟩
    rw [map_zpow,chart.apply_symm_apply]
    simpa only [inv_one,one_mul,mul_one] using hk

private def omitFiber (j : J) :
    Ends (fun x : Σ e : J, {k : J // k ≠ e} => x.2.val) j ≃ {e : J // e ≠ j} where
  toFun q := ⟨q.val.1,fun eq => q.val.2.property (q.property.trans eq.symm)⟩
  invFun e := ⟨⟨e.val,⟨j,e.property.symm⟩⟩,rfl⟩
  left_inv := by
    rintro ⟨⟨e,⟨k,keep⟩⟩,loc⟩
    change k = j at loc
    subst k
    rfl
  right_inv _ := rfl

private theorem omit_mass [Fintype J] [∀ e : J, Fintype {k : J // k ≠ e}] (j : J) :
    total (fun x : Σ e : J, {k : J // k ≠ e} => x.2.val) (fun _ => 1) j =
      Fintype.card J - 1 := by
  classical
  rw [sum_over]
  calc _ = ∑ _ : {e : J // e ≠ j}, (1 : ℕ) := Fintype.sum_equiv (omitFiber j) _ _ (fun _ => rfl)
       _ = _ := by
         have count : Fintype.card {e : J // e = j} = 1 :=
           Fintype.card_eq_one_iff.mpr ⟨⟨j,rfl⟩,fun q => Subtype.ext q.property⟩
         simpa only [Finset.sum_const, Finset.card_univ, smul_eq_mul,mul_one,count] using
           (Fintype.card_subtype_compl (fun e : J => e = j))

variable [Fintype J] [Nontrivial J] [Fintype B] [DecidableEq B] [Nontrivial B]

/-- Copy the group once for each index, retaining all other peripherals
on that copy. Every surviving group pair is assumed relatively
indecomposable. -/
def FreePairFamily.ofSingleDeletions
    (clean : ∀ e : J, ¬ HasFreeSplitting (fun j : {j : J // j ≠ e} => (chart.symm (rim j.val)).toWord)) :
    FreePairFamily rim := by
  classical
  let _ (e : J) : Fintype {j : J // j ≠ e} := Fintype.ofFinite _
  exact {
    Parts := J
    Alphabet _ := B
    nontrivialAlphabet _ := inferInstance
    Boundary e := {j : J // j ≠ e}
    rim _ j := chart.symm (rim j.val)
    map := omitOne rim chart
    irreducible := clean
    sheets := Fintype.card J - 1
    positive := Nat.sub_pos_of_lt Fintype.one_lt_card
    uniform := omit_mass
  }

theorem FreePairFamily.single_deletions_defect
    (clean : ∀ e : J, ¬ HasFreeSplitting (fun j : {j : J // j ≠ e} => (chart.symm (rim j.val)).toWord)) :
    (FreePairFamily.ofSingleDeletions rim chart clean).defect =
      (Fintype.card J : ℤ) * ((Nat.card B : ℤ) - 1) := by
  change (∑ _ : J, ((Nat.card B : ℤ) - 1)) = _
  simp [mul_sub]

variable {G Q E I : Type} [Group G] [Group Q] [Fintype Q] [Fintype E] [Nontrivial E] [Fintype I]

/-- Peripherals that can each be omitted without introducing a free
splitting in a normal cover admit a strict improvement in normalized
Euler defect. -/
theorem Cover.improvement_of_single_deletions (target : I → G) (π : G →* Q)
    (onto : Function.Surjective π) [Nontrivial (Cover.Elevation π target)]
    (basis : FreeGroup B ≃* π.ker)
    (rank : (Nat.card B : ℤ) - 1 = (Fintype.card Q : ℤ) * ((Nat.card E : ℤ) - 1))
    (clean : ∀ e : Cover.Elevation π target, ¬ HasFreeSplitting (fun j : {j // j ≠ e} =>
      (basis.symm (Cover.rim π onto target j.val)).toWord)) :
    ∃ S : FreePairFamily target, (S.sheets : ℤ) * ((Nat.card E : ℤ) - 1) < S.defect := by
  classical
  let J := Cover.Elevation π target
  let P := FreePairFamily.ofSingleDeletions (Cover.rim π onto target) basis clean
  let q := Fintype.card Q
  let r := (Nat.card E : ℤ) - 1
  let S := P.post (Cover.map π onto target) q Fintype.card_pos (Cover.sheets π onto target)
  have count : 1 < Fintype.card J := Fintype.one_lt_card
  have positive : 0 < (q : ℤ) * r := by
    have qPos : 0 < (q : ℤ) := by exact_mod_cast Fintype.card_pos (α := Q)
    have rPos : 1 < Nat.card E := Finite.one_lt_card_iff_nontrivial.mpr inferInstance
    exact mul_pos qPos (by dsimp [r]; omega)
  have defect : S.defect = (Fintype.card J : ℤ) * ((q : ℤ) * r) := by
    exact (P.post_defect _ _ _ _).trans ((FreePairFamily.single_deletions_defect _ _ _).trans (congrArg (fun z => (Fintype.card J : ℤ) * z) rank))
  refine ⟨S,?_⟩
  rw [defect]
  change ((q * (Fintype.card J - 1) : ℕ) : ℤ) * r <
    (Fintype.card J : ℤ) * ((q : ℤ) * r)
  rw [Nat.cast_mul]
  calc _ = ((Fintype.card J - 1 : ℕ) : ℤ) * ((q : ℤ) * r) := by ac_rfl
       _ < _ := mul_lt_mul_of_pos_right (by exact_mod_cast Nat.sub_lt (by omega : 0 < Fintype.card J) Nat.one_pos) positive

end
end WellNestedWordProblem.RelativeSurfaceMaps.Relative

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.Relative.Cover.improvement_of_single_deletions
