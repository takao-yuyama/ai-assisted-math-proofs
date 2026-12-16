import WNSurfaceGraphPolygonRetract
import WNSurfaceOrientationExclusion
namespace WellNestedWordProblem.SurfaceGraph.Polygon
open WellNestedWordProblem.SurfaceOrientation
open WellNestedWordProblem.SurfaceMCFG Cayley WellNestedMCFG TreeAdjoiningLanguages.MonoidWordMarking MullerSchupp.GrammarDifferences
attribute [local instance] WNPlane.projectInstance
variable {I G T:Type} [Group G] {ev:T→G}

/-- A nontrivial orientable quadratic relator gives a closed surface
retract of positive genus, even if some other generators split off freely. -/
theorem positive_surface (w:Word I) (h:Quadratic w) (essential:value FreeGroup.of w≠1) :
    ∃g:ℕ,0<g ∧ ∃p:SurfaceMCFG.Cayley.Vertex g→*PolygonGroup w,∃r:PolygonGroup w→*SurfaceMCFG.Cayley.Vertex g,r.comp p=.id _ := by
  let n := normalForm w h
  have pos : 0<n.pairs.length := by
    by_contra! zero
    have nil := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero zero)
    apply essential
    rw [n.correct,nil,hnil]
  exact ⟨_,pos,embedHandles n,handles_retract n⟩

theorem no_quadratic (w:Word I) (q:Quadratic w) (essential:value FreeGroup.of w≠1)
    (m:Marking ev) (wp:IsWellNestedMCFL {ls | read ev ls=1}) (φ:PolygonGroup w→*G) : ¬Function.Injective φ := by
  intro inj
  obtain ⟨g,positive,p,r,back⟩ := positive_surface w q essential
  let j := φ.comp p
  have ji : Function.Injective j := inj.comp (Function.LeftInverse.injective (DFunLike.congr_fun back))
  by_cases genus:g=1
  · subst g; let t := torusEmbedding
    exact WNPlane.no_plane m wp ⟨⟨j∘t.toFun,ji.comp t.injective,
      (congrArg j t.zero).trans j.map_one,fun x y=>(congrArg j (t.add x y)).trans (j.map_mul _ _)⟩⟩
  · exact WellNestedWordProblem.SurfaceSubgroup.no_embedding m wp g (by omega) ⟨j,j.map_one,j.map_mul⟩ ji

#print axioms positive_surface
#print axioms no_quadratic
end WellNestedWordProblem.SurfaceGraph.Polygon
