import WellNestedWordProblem.RelativeSurfaceMaps.ExplicitRelativeCyclicActions
import WellNestedWordProblem.RelativeSurfaceMaps.CylinderOrbitSeparation
import WNBassMarkedPorts
import WNGraphPairMinimalMultiword
import WellNestedWordProblem.RelativeSurfaceMaps.CircuitSplitting

/-! A terminal port marking in a finite free basis has a minimal
representative. In that marking the two explicit cyclic certificates
are still excluded, so only the pants or rigid case can occur. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.Refinement.RelativeCyclicTree

open MullerSchupp.GroupTree WellNestedWordProblem.BassSerre
attribute [local instance] WNPlane.projectInstance

variable {G I : Type} [Group G] {old new : I → G}

/-- Conjugating each mark independently does not change the family
of relative cyclic actions. -/
def conjugateMarks (S : RelativeCyclicTree old)
    (conjugate : ∀ i, ∃ g : G, new i = (MulAut.conj g) (old i)) :
    RelativeCyclicTree new where
  V := S.V
  tree := S.tree
  action := S.action
  no_inversion := S.no_inversion
  leafless := S.leafless
  finite_vertices := S.finite_vertices
  finite_edges := S.finite_edges
  no_global_fixed := S.no_global_fixed
  cyclic_edges := S.cyclic_edges
  fixed_mark i := by
    obtain ⟨g,eq⟩ := conjugate i
    obtain ⟨v,fix⟩ := S.fixed_mark i
    refine ⟨S.action.act g v,?_⟩
    rw [eq]
    exact Cylinders.conjugate_fixes (a := S.action) g fix

end WellNestedWordProblem.RelativeSurfaceMaps.Refinement.RelativeCyclicTree

namespace WellNestedWordProblem.RelativeSurfaceMaps.MarkedAtlas.RelativeTree.Atlas

open MullerSchupp.GroupTree WellNestedWordProblem.BassSerre WellNestedWordProblem.BassSerre.CyclicVertex WNPlane.FreeFactors
open WellNestedWordProblem.GraphPair.Whitehead WellNestedWordProblem.RelativeSurfaceMaps.Refinement WellNestedWordProblem.SurfaceGraph.Polygon
attribute [local instance] WNPlane.projectInstance

variable {G V : Type} [Group G] {t : Rooted V} {a : Action G V t}
variable (A : Atlas a) (o : A.Old)

structure NormalizedPortChart (E : Type) where
  word : Multiword (A.Port o) E
  chart : Marked A.domain o.val A.gen word
  minimal : Minimal word
  positive : ∀ p, 0 < (word p).length
  nonsplit : ¬ HasFreeSplitting word
  no_amalgam : ¬ RelativeAmalgam word
  no_hnn : ¬ RelativeHNN word

variable {E : Type}

theorem normalized_port_chart [Fintype E] [DecidableEq E]
    (basis : Fix a (A.domain.point o.val) ≃* FreeGroup E)
    (nonsplit : ¬ HasFreeSplitting (fun p => (basis (A.rim o p)).toWord))
    (terminal : IsEmpty (RelativeCyclicTree (A.rim o))) :
    Nonempty (NormalizedPortChart A o E) := by
  classical
  let original := multiword A.domain o.val A.gen basis
  obtain ⟨w,rep,minimal⟩ := minimize original
  obtain ⟨chart⟩ := WellNestedWordProblem.BassSerre.CyclicVertex.marked A.domain o.val A.gen basis rep
  have read (p : A.Port o) :
      chart.basis (eval (w p)) = chart.turn p * A.rim o p * (chart.turn p)⁻¹ := by
    rw [← value_eq]
    exact chart.reads p
  have nontrivial (p : A.Port o) : A.rim o p ≠ 1 := by
    intro one
    apply A.live_port o p
    change IsOfFinOrder (A.rim o p)
    rw [one]
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨1,by decide,one_pow _⟩
  have drop (p : A.Port o) :
      A.rim o p = (chart.turn p)⁻¹ * chart.basis (eval (w p)) * chart.turn p := by
    rw [read]
    group
  have positive (p : A.Port o) : 0 < (w p).length := by
    apply List.length_pos_iff.mpr
    intro nil
    have one : eval (w p) = 1 := by rw [nil]; rfl
    apply nontrivial p
    rw [drop,one,map_one,mul_one,inv_mul_cancel]
  have uncut : ¬ HasFreeSplitting w := by
    intro split
    apply nonsplit
    obtain ⟨e,turn⟩ := rep
    choose k keep using turn
    apply HasFreeSplitting.of_conjugate_equiv e _ split
    intro p
    refine ⟨k p,?_⟩
    change e (eval (original p)) = _
    rw [keep]
    group
  let e := chart.basis.symm
  have no_split (split : RelativeAmalgam w ∨ RelativeHNN w) : False := by
    obtain ⟨S⟩ := split.elim (RelativeAmalgam.exists_cyclic_tree w) (RelativeHNN.exists_cyclic_tree w)
    have rel (p : A.Port o) : ∃ g : FreeGroup E,
        (e ∘ A.rim o) p = (MulAut.conj g) (eval (w p)) := by
      refine ⟨(e (chart.turn p))⁻¹,?_⟩
      change e (A.rim o p) = (MulAut.conj ((e (chart.turn p))⁻¹)) (eval (w p))
      rw [MulAut.conj_apply,inv_inv]
      have move := congrArg e (drop p)
      simpa only [map_mul,map_inv,MulEquiv.symm_apply_apply,e] using move
    exact terminal.false ((S.conjugateMarks rel).pull e)
  exact ⟨⟨w,chart,minimal,positive,uncut,fun h => no_split (Or.inl h),fun h => no_split (Or.inr h)⟩⟩

end WellNestedWordProblem.RelativeSurfaceMaps.MarkedAtlas.RelativeTree.Atlas

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.Refinement.RelativeCyclicTree.conjugateMarks
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.MarkedAtlas.RelativeTree.Atlas.normalized_port_chart
