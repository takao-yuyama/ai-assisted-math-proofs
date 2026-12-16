import WellNestedWordProblem.AnnulusSplitting.OneSidedTrack

/-! Least complexity among one-sided normal types with one marker per edge. -/

namespace WellNestedWordProblem.Geometry.NormalPattern

open WNExternal.OpenAI.Polyhedron

variable {V G A : Type} [Fintype V] [DecidableEq V] [Group G] [MulAction Gᵐᵒᵖ A]
variable {K : AbstractSimplicialComplex V} {v : Voltage K G}

/-- Minimization at a fixed cover preserves edge injectivity because the
vertex-supported components erased at a limiting position only delete markers. -/
theorem exists_edgeInjective_noncoorientable_hyperbolic_minimizer
    (witness : ∃ (n : ℕ) (s : NormalType (LiftIncidence v A) (Fin n)),
      s.Noncoorientable ∧ Function.Injective s.edge) :
    ∃ (n : ℕ) (s : NormalType (LiftIncidence v A) (Fin n)) (p : Positions n),
      (s.Noncoorientable ∧ Function.Injective s.edge) ∧
      (∀ (m : ℕ) (r : NormalType (LiftIncidence v A) (Fin m)),
        (r.Noncoorientable ∧ Function.Injective r.edge) → n ≤ m) ∧
      ∀ (r : NormalType (LiftIncidence v A) (Fin n)) q,
        (r.Noncoorientable ∧ Function.Injective r.edge) →
        hyperbolicLength K n ((LiftedCell.incidenceCover v A).project s) p ≤
          hyperbolicLength K n ((LiftedCell.incidenceCover v A).project r) q := by
  apply exists_hyperbolic_minimizer_of_erasable_vertex_components v A _ witness
  intro n s admissible root x supported m numbering
  exact ⟨((s.eraseComponent root).noncoorientable_reindex_iff numbering).mpr
      (s.noncoorientable_eraseComponent_of_vertex admissible.1 supported),
    (admissible.2.comp Subtype.val_injective).comp numbering.injective⟩

end WellNestedWordProblem.Geometry.NormalPattern

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron

attribute [local instance] WNPlane.projectInstance cosetAction

variable {V G : Type} [Fintype V] [DecidableEq V] [Group G]
variable {K : AbstractSimplicialComplex V} (v : Voltage K G)

/-- A weight-then-length minimum over edge-injective noncoorientable types in
infinite cyclic covers of the same finite complex. -/
structure MinimalOneSidedNormalType where
  period : G
  live : Function.Injective (fun j : ℤ => period ^ j)
  weight : ℕ
  pattern : NormalType (LiftIncidence v (Geometry.Schreier.Vertex period)) (Fin weight)
  positions : Positions weight
  noncoorientable : pattern.Noncoorientable
  edge_injective : Function.Injective pattern.edge
  least_weight (c : G) (n : ℕ) (s : NormalType (LiftIncidence v (Geometry.Schreier.Vertex c)) (Fin n)) :
    Function.Injective (fun j : ℤ => c ^ j) → s.Noncoorientable → Function.Injective s.edge → weight ≤ n
  least_length (c : G) (s : NormalType (LiftIncidence v (Geometry.Schreier.Vertex c)) (Fin weight))
      (p : Positions weight) :
    Function.Injective (fun j : ℤ => c ^ j) → s.Noncoorientable → Function.Injective s.edge →
    hyperbolicLength K weight ((LiftedCell.incidenceCover v (Geometry.Schreier.Vertex period)).project pattern)
      positions ≤ hyperbolicLength K weight ((LiftedCell.incidenceCover v (Geometry.Schreier.Vertex c)).project s) p

theorem nonempty_minimalOneSidedNormalType
    (witness : ∃ (a : G) (n : ℕ) (s : NormalType (LiftIncidence v (Geometry.Schreier.Vertex a)) (Fin n)),
      Function.Injective (fun j : ℤ => a ^ j) ∧ s.Noncoorientable ∧ Function.Injective s.edge) :
    Nonempty (MinimalOneSidedNormalType v) := by
  let eligible : Set G := {c | Function.Injective (fun j : ℤ => c ^ j) ∧
    ∃ (n : ℕ) (s : NormalType (LiftIncidence v (Geometry.Schreier.Vertex c)) (Fin n)),
      s.Noncoorientable ∧ Function.Injective s.edge}
  obtain ⟨a, n, s, live, oneSided⟩ := witness
  obtain ⟨c, m, r, p, admissible, least, shortest⟩ :=
    exists_hyperbolic_minimizer_across_cyclic_covers v eligible ⟨a, live, n, s, oneSided⟩
      (fun _ _ t => t.Noncoorientable ∧ Function.Injective t.edge)
      (fun d => exists_edgeInjective_noncoorientable_hyperbolic_minimizer d.property.2)
  refine ⟨⟨c.val, c.property.1, m, r, p, admissible.1, admissible.2, ?_, ?_⟩⟩
  · intro d k t hd ht injective
    exact least ⟨d, hd, k, t, ht, injective⟩ k t ⟨ht, injective⟩
  · intro d t q hd ht injective
    exact shortest ⟨d, hd, m, t, ht, injective⟩ t q ⟨ht, injective⟩

end WellNestedWordProblem.AnnulusSplitting.Tracks

#print axioms WellNestedWordProblem.Geometry.NormalPattern.exists_edgeInjective_noncoorientable_hyperbolic_minimizer
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.nonempty_minimalOneSidedNormalType
