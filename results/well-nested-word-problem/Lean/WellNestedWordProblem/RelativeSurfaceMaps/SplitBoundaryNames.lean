import WellNestedWordProblem.RelativeSurfaceMaps.NamedSurfaces

/-! The finite boundary names for a single replacement component. -/

namespace WellNestedWordProblem.SurfaceGraph.OpenSurface

/-- The inserted boundary takes the next-to-last position. The
chosen old boundary is last and the remaining boundaries retain order. -/
def splitBoundaryIndices {b : ℕ} (pivot : Fin (b+1)) : Fin (b+2) ≃ Fin (b+1) ⊕ PUnit :=
  (finSuccEquiv' (Fin.last b).castSucc).trans
    (((finSuccEquivLast.trans (finSuccEquiv' pivot).symm).optionCongr).trans
      (Equiv.optionEquivSumPUnit _))

@[simp] theorem split_boundary_indices_ordinary {b : ℕ} (pivot : Fin (b+1)) (i : Fin b) :
    splitBoundaryIndices pivot i.castSucc.castSucc = .inl (pivot.succAbove i) := by
  have below : i.castSucc.castSucc < (Fin.last b).castSucc := by
    exact i.isLt
  simp only [splitBoundaryIndices,Equiv.trans_apply,finSuccEquiv'_below below,
    Equiv.optionCongr_apply,Option.map_some,finSuccEquivLast_castSucc,finSuccEquiv'_symm_some,
    Equiv.optionEquivSumPUnit_some]

@[simp] theorem split_boundary_indices_inserted {b : ℕ} (pivot : Fin (b+1)) :
    splitBoundaryIndices pivot (Fin.last b).castSucc = .inr PUnit.unit := by
  simp only [splitBoundaryIndices,Equiv.trans_apply,finSuccEquiv'_at,Equiv.optionCongr_apply,
    Option.map_none,Equiv.optionEquivSumPUnit_none]

@[simp] theorem split_boundary_indices_last {b : ℕ} (pivot : Fin (b+1)) :
    splitBoundaryIndices pivot (Fin.last (b+1)) = .inl pivot := by
  have notLast : (Fin.last b).castSucc ≠ Fin.last (b+1) := Fin.castSucc_ne_last _
  rw [←Fin.succAbove_ne_last_last notLast]
  simp only [splitBoundaryIndices,Equiv.trans_apply,finSuccEquiv'_succAbove,
    Equiv.optionCongr_apply,Option.map_some,finSuccEquivLast_last,finSuccEquiv'_symm_none,
    Equiv.optionEquivSumPUnit_some]

/-- Separate the fiber at a chosen index from the remaining fibers. -/
def isolateFiber {V : Type} [DecidableEq V] (F : V → Type) (v : V) :
    ((z : {z : V // z ≠ v}) × F z.val) ⊕ F v ≃ ((z : V) × F z) where
  toFun
    | .inl ⟨z,j⟩ => ⟨z.val,j⟩
    | .inr j => ⟨v,j⟩
  invFun p := if h : p.1 = v then .inr (h ▸ p.2) else .inl ⟨⟨p.1,h⟩,p.2⟩
  left_inv p := by
    rcases p with ⟨z,j⟩|j
    · simp only [dite_eq_right z.property]
    · simp
  right_inv p := by
    rcases p with ⟨z,j⟩
    by_cases same : z = v
    · subst z
      simp
    · simp only [dite_eq_right same]

variable {V J : Type} [DecidableEq V] {width : V → ℕ}

private def appendName (names : ((z : V) × Fin (width z + 1)) ≃ J) (v : V) :
    (((z : {z : V // z ≠ v}) × Fin (width z.val + 1)) ⊕ (Fin (width v+1) ⊕ PUnit)) ≃ J ⊕ PUnit :=
  (Equiv.sumAssoc _ _ _).symm.trans
    (((isolateFiber (fun z => Fin (width z+1)) v).sumCongr (Equiv.refl _)).trans
      (names.sumCongr (Equiv.refl _)))

/-- Restore the original names after replacing one component, together
with one additional name for the inserted boundary. -/
def extendedBoundaryNames
    (names : ((z : V) × Fin (width z + 1)) ≃ J) (v : V) (p : Fin (width v+1)) :
    (((z : {z : V // z ≠ v}) × Fin (width z.val + 1)) ⊕ Fin (width v+2)) ≃ J ⊕ PUnit :=
  ((Equiv.refl _).sumCongr (splitBoundaryIndices p)).trans (appendName names v)

@[simp] theorem extended_boundary_names_outside
    (names : ((z : V) × Fin (width z + 1)) ≃ J) (v : V)
    (p : Fin (width v+1)) (z : {z : V // z ≠ v}) (j : Fin (width z.val+1)) :
    extendedBoundaryNames names v p (.inl ⟨z,j⟩) = .inl (names ⟨z.val,j⟩) := rfl

@[simp] theorem extended_boundary_names_ordinary
    (names : ((z : V) × Fin (width z + 1)) ≃ J) (v : V)
    (p : Fin (width v+1)) (i : Fin (width v)) :
    extendedBoundaryNames names v p (.inr i.castSucc.castSucc) =
      .inl (names ⟨v,p.succAbove i⟩) := by
  change appendName names v (.inr (splitBoundaryIndices p i.castSucc.castSucc)) = _
  rw [split_boundary_indices_ordinary]
  rfl

@[simp] theorem extended_boundary_names_inserted
    (names : ((z : V) × Fin (width z + 1)) ≃ J) (v : V) (p : Fin (width v+1)) :
    extendedBoundaryNames names v p (.inr (Fin.last (width v)).castSucc) = .inr PUnit.unit := by
  change appendName names v (.inr (splitBoundaryIndices p (Fin.last (width v)).castSucc)) = _
  rw [split_boundary_indices_inserted]
  rfl

@[simp] theorem extended_boundary_names_last
    (names : ((z : V) × Fin (width z + 1)) ≃ J) (v : V) (p : Fin (width v+1)) :
    extendedBoundaryNames names v p (.inr (Fin.last (width v+1))) = .inl (names ⟨v,p⟩) := by
  change appendName names v (.inr (splitBoundaryIndices p (Fin.last (width v+1)))) = _
  rw [split_boundary_indices_last]
  rfl

end WellNestedWordProblem.SurfaceGraph.OpenSurface

#print axioms WellNestedWordProblem.SurfaceGraph.OpenSurface.extendedBoundaryNames
