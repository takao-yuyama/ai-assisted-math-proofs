import WNSurfaceGraphGradedAtlas
import WNSurfaceGraphSynchronizedCovers
namespace WellNestedWordProblem.SurfaceGraph.Degree
open WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Schreier WellNestedMCFG TreeAdjoiningLanguages.MonoidWordMarking MullerSchupp.GrammarDifferences
attribute [local instance] WNPlane.projectInstance
variable {V I G T:Type} [Fintype V] [Fintype I] [Group G] {ev:T→G}

private theorem same_nontrivial {x y:G} (h:Ratio.Same x y) (live:y≠1) : x≠1 := by
  rintro rfl; rcases h with pos|neg
  · obtain ⟨s,eq⟩:=isConj_iff.mp pos; exact live (by simpa using eq.symm)
  · obtain ⟨s,eq⟩:=isConj_iff.mp neg; exact live (inv_eq_one.mp (by simpa using eq.symm))

/-- Arbitrary quadratic surface-spine peripheral lists, at all vertices
at once, admit synchronized finite vertex covers for all cyclic edges. -/
theorem weighted_charts (m:Marking ev) (wp:IsWellNestedMCFL {w | read ev w=1})
    (circle:I→G) (infinite:∀i,MullerSchupp.ParentCosets.InfiniteOrder (circle i))
    (X J:V→Type) [∀v,Fintype (J v)] (W:∀v,J v→Polygon.Word (X v)) (once:∀v,Function.Bijective (letterAt (W v)))
    (f:∀v,X v→G) (site:(Σv,J v)→I) (deg:(Σv,J v)→ℕ) (positive:∀t,0<deg t)
    (attaches:∀t:Σv,J v,Ratio.Same (value (f t.1) (W t.1 t.2)) ((circle (site t))^(deg t))) :
    ∃K:I→ℕ,(∀i,0<K i) ∧ (∀t,deg t∣K (site t) ∧ 3≤K (site t)/deg t) ∧
      ∀v,∃(N:Subgroup (FreeGroup (X v))) (_:N.Normal) (_:N.FiniteIndex),
        ∀j (s:FreeGroup (X v)) (k:ℕ),s*(value FreeGroup.of (W v j))^k*s⁻¹∈N ↔ K (site ⟨v,j⟩)/deg ⟨v,j⟩∣k := by
  obtain ⟨K,good,index,agrees⟩:=Ratio.synchronized m wp circle infinite site deg positive
  refine ⟨K,good,index,fun v=>chart_cover (W v) (once v) (f v) _ ?_ (fun i=>(index ⟨v,i⟩).2) ?_⟩
  · intro i
    apply same_nontrivial (attaches ⟨v,i⟩)
    rw [←WNPlane.natPow_project]
    exact infinite _ _ (positive ⟨v,i⟩)
  · intro i j h
    exact agrees ⟨v,i⟩ ⟨v,j⟩ ((attaches ⟨v,i⟩).symm.trans (h.trans (attaches ⟨v,j⟩)))

#print axioms weighted_charts
end WellNestedWordProblem.SurfaceGraph.Degree
