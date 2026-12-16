import WNGraphFiniteCuts

namespace WellNestedWordProblem.GraphEnds

open CategoryTheory SimpleGraph

variable {V : Type} {D : SimpleGraph V}

/-- A finite family of distinct ends can all be distinguished at the same
finite vertex obstacle. Conversely, distinct infinite components at one
obstacle give distinct ends. -/
theorem end_family_iff_infinite_complement_components [D.LocallyFinite]
    (connected : D.Preconnected) (n : ℕ) :
    (∃ e : Fin n → D.end, Function.Injective e) ↔
      ∃ B : Finset V, ∃ C : Fin n → D.ComponentCompl B,
        Function.Injective C ∧ ∀ i, (C i).supp.Infinite := by
  classical
  constructor
  · rintro ⟨e,inj⟩
    have pair (ij : Fin n × Fin n) : ∃ B : Finset V, ij.1 ≠ ij.2 →
        (e ij.1).val (Opposite.op B) ≠ (e ij.2).val (Opposite.op B) := by
      by_cases same : ij.1 = ij.2
      · exact ⟨∅,fun diff => (diff same).elim⟩
      · obtain ⟨B,distinct⟩ := exists_obstacle_of_end_ne (fun eq => same (inj eq))
        exact ⟨B,fun _ => distinct⟩
    choose obstacles detect using pair
    let B := (Finset.univ : Finset (Fin n × Fin n)).biUnion obstacles
    refine ⟨B,fun i => (e i).val (Opposite.op B),?_,
      fun i => D.end_componentCompl_infinite (e i) (Opposite.op B)⟩
    intro i j same
    by_contra different
    have inc : obstacles (i,j) ⊆ B := by
      intro v hv
      exact Finset.mem_biUnion.mpr ⟨(i,j),Finset.mem_univ _,hv⟩
    let f := opHomOfLE inc
    have move := congrArg (fun x => D.componentComplFunctor.map f x) same
    exact detect (i,j) different (((e i).prop f).symm.trans (move.trans ((e j).prop f)))
  · rintro ⟨B,C,inj,infinite⟩
    choose e detect using fun i => exists_end_at_component connected (C i) (infinite i)
    refine ⟨e,fun i j eq => inj ?_⟩
    exact (detect i).symm.trans ((congrArg (fun e : D.end => e.val (Opposite.op B)) eq).trans (detect j))

end WellNestedWordProblem.GraphEnds

#print axioms WellNestedWordProblem.GraphEnds.end_family_iff_infinite_complement_components
