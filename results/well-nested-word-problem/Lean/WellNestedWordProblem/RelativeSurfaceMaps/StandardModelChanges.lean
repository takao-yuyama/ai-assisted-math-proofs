import WellNestedWordProblem.RelativeSurfaceMaps.StandardQuadraticModels

/-! Standard models retain the exact boundary correspondence through
a relabeling, a boundary rotation, and a split alphabet embedding. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.Relative.StandardQuadraticModels

open WellNestedWordProblem.SurfaceGraph WellNestedWordProblem.SurfaceGraph.Polygon

variable {X Y J L : Type} {word : J → Word X} {other : L → Word X}

/-- Change the boundary labels and conjugate the corresponding readings. -/
def conjugateRows (R : StandardQuadraticModels word) (e : L ≃ J) (turn : L → FreeGroup X)
    (reads : ∀ j, value FreeGroup.of (other j) =
      turn j * value FreeGroup.of (word (e j)) * (turn j)⁻¹) :
    StandardQuadraticModels other where
  V := R.V
  finite := R.finite
  genus := R.genus
  extra := R.extra
  names := R.names.trans e.symm
  chart := R.chart
  retracts := R.retracts
  base v j := R.base v j * (turn (e.symm (R.names ⟨v,j⟩)))⁻¹
  reads v j := by
    rw [Equiv.trans_apply,reads,e.apply_symm_apply,R.reads]
    simp only [mul_inv_rev,inv_inv]
    group

/-- Place the chart in a larger alphabet without changing its boundary
labels or the retractions of its component groups. -/
def mapAlphabet (R : StandardQuadraticModels word) {next : J → Word Y}
    (lift : FreeGroup X →* FreeGroup Y) (back : FreeGroup Y →* FreeGroup X)
    (inverse : back.comp lift = MonoidHom.id _)
    (reads : ∀ j, lift (value FreeGroup.of (word j)) = value FreeGroup.of (next j)) :
    StandardQuadraticModels next where
  V := R.V
  finite := R.finite
  genus := R.genus
  extra := R.extra
  names := R.names
  chart v := lift.comp (R.chart v)
  retracts v := by
    obtain ⟨r,old⟩ := R.retracts v
    refine ⟨r.comp back,?_⟩
    apply FreeGroup.ext_hom
    intro x
    change r (back (lift (R.chart v (FreeGroup.of x)))) = _
    rw [show back (lift (R.chart v (FreeGroup.of x))) = _ from DFunLike.congr_fun inverse _]
    exact DFunLike.congr_fun old _
  base v j := lift (R.base v j)
  reads v j := by
    change lift (R.chart v ((freeModel (R.genus v) (R.extra v)).generators.boundary j)) = _
    rw [R.reads,map_mul,map_mul,map_inv,map_inv,reads]

/-- A family with no boundary labels uses no surface components. -/
def empty (word : Empty → Word X) : StandardQuadraticModels word where
  V := Empty
  finite := inferInstance
  genus v := v.elim
  extra v := v.elim
  names :=
    { toFun := fun p => p.1.elim
      invFun := fun e => e.elim
      left_inv := fun p => p.1.elim
      right_inv := fun e => e.elim }
  chart v := v.elim
  retracts v := v.elim
  base v := v.elim
  reads v := v.elim

/-- Independently realizable families can be combined without
identifying any of their boundary labels. -/
def sum (R : StandardQuadraticModels word) (T : StandardQuadraticModels other) :
    StandardQuadraticModels (Sum.elim word other) where
  V := R.V ⊕ T.V
  finite := inferInstance
  genus := Sum.elim R.genus T.genus
  extra := Sum.elim R.extra T.extra
  names :=
    { toFun := fun
        | ⟨.inl v,j⟩ => .inl (R.names ⟨v,j⟩)
        | ⟨.inr v,j⟩ => .inr (T.names ⟨v,j⟩)
      invFun := fun
        | .inl j => let v := R.names.symm j; ⟨.inl v.1,v.2⟩
        | .inr j => let v := T.names.symm j; ⟨.inr v.1,v.2⟩
      left_inv := by
        rintro ⟨v,j⟩
        cases v
        · let first (p : (z : R.V) × Fin (R.extra z+1)) :
              (z : R.V ⊕ T.V) × Fin (Sum.elim R.extra T.extra z+1) := ⟨.inl p.1,p.2⟩
          exact congrArg first (R.names.symm_apply_apply _)
        · let last (p : (z : T.V) × Fin (T.extra z+1)) :
              (z : R.V ⊕ T.V) × Fin (Sum.elim R.extra T.extra z+1) := ⟨.inr p.1,p.2⟩
          exact congrArg last (T.names.symm_apply_apply _)
      right_inv := by
        intro j
        cases j
        · exact congrArg Sum.inl (R.names.apply_symm_apply _)
        · exact congrArg Sum.inr (T.names.apply_symm_apply _) }
  chart | .inl v => R.chart v | .inr v => T.chart v
  retracts | .inl v => R.retracts v | .inr v => T.retracts v
  base | .inl v => R.base v | .inr v => T.base v
  reads | .inl v => R.reads v | .inr v => T.reads v

end WellNestedWordProblem.RelativeSurfaceMaps.Relative.StandardQuadraticModels

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.Relative.StandardQuadraticModels.conjugateRows
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.Relative.StandardQuadraticModels.mapAlphabet
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.Relative.StandardQuadraticModels.sum
