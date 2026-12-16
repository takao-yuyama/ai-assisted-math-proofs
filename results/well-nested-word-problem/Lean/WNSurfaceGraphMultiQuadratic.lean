import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
import WNSurfaceGraphMultiIsolated
import WNSurfaceGraphMultiReduction
namespace WellNestedWordProblem.SurfaceGraph.Polygon
open WellNestedWordProblem.SurfaceOrientation WellNestedWordProblem.SurfaceMCFG Cayley
variable {X:Type}

private theorem classify_aux (n:ℕ) : ∀{X:Type} [Finite X] (F:Rows X),F.length≤n→Quadratic F.flatten→Alternative F := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro X _ F cap h
    cases F with
    | nil=>exact Or.inl ⟨X,inferInstance,⟨emptyFree X⟩⟩
    | cons w F=>
      by_cases cross:∃a∈w,flip a∈F.flatten
      · obtain ⟨k,N,small,q,⟨e⟩⟩ := shrink w F h cross
        exact transport e.symm (ih N.length (small.trans_le cap) N le_rfl q)
      · obtain ⟨hw,hr,separate⟩ := isolated (u:=w) (v:=F.flatten) h cross
        by_cases trivial:value FreeGroup.of w=1
        · apply same_ignoring w F trivial
          exact ih F.length (by simp at cap; omega) F le_rfl hr
        · apply isolated_surface w F hw trivial
          intro r membership a occurs used
          exact separate a.1 used (uses_mem (List.mem_flatten.mpr ⟨r,membership,occurs⟩))

/-- A finite presentation whose concatenated relators form an orientable
quadratic multiword presents a free group or contains a positive-genus
closed orientable surface group. -/
theorem alternative [Finite X] (F:Rows X) (h:Quadratic F.flatten) : Alternative F :=
  classify_aux F.length F le_rfl h

theorem surface_of_nonfree [Finite X] (F:Rows X) (h:Quadratic F.flatten) (nf:¬IsFreeGroup (MultiGroup F)) :
    ∃g,0<g ∧ ∃φ:SurfaceMCFG.Cayley.Vertex g→*MultiGroup F,Function.Injective φ := by
  rcases alternative F h with ⟨B,_,⟨f⟩⟩|surface
  · exact (nf (IsFreeGroup.ofMulEquiv f)).elim
  · exact surface

#print axioms surface_of_nonfree
end WellNestedWordProblem.SurfaceGraph.Polygon
