import WNBassAdmissibleSewingData
import WNSurfaceGraphSewBoundarySystem
namespace WellNestedWordProblem.RelativeSurfaceMaps
open MullerSchupp.GroupTree WNPlane.FreeFactors WellNestedWordProblem.SurfaceGraph WellNestedWordProblem.SurfaceGraph.Sewing WellNestedWordProblem.SurfaceOrientation WellNestedWordProblem.SurfaceMCFG Cayley
open WellNestedMCFG TreeAdjoiningLanguages.MonoidWordMarking MullerSchupp.GrammarDifferences
attribute [local instance] WNPlane.projectInstance
variable {G T:Type} [Group G] {ev:T→G} {A:BassSerre.CyclicVertex.CylinderAtlas G}
theorem Family.surface (F:Family A) (m:Marking ev) (wp:IsWellNestedMCFL {w|read ev w=1}):
    ∃g,0<g ∧ ∃j:SurfaceMCFG.Cayley.Vertex g→*G,Function.Injective j:=by
  classical
  obtain ⟨D⟩:=F.synchronized m wp
  obtain ⟨r,h⟩:=D.rotates
  obtain ⟨b⟩:=D.occupied
  apply D.system.sew b r
  intro e
  refine ⟨(h e).1,?_⟩
  change A.a.act (D.socket (r e))⁻¹ (D.s (r e).1)≠A.a.act (D.socket e)⁻¹ (D.s e.1)
  rw [D.actual,D.actual]
  exact (h e).2
theorem no_family (m:Marking ev) (wp:IsWellNestedMCFL {w|read ev w=1}):IsEmpty (Family A):=by
  refine ⟨fun F=>?_⟩
  obtain ⟨g,pos,j,inj⟩:=F.surface m wp
  by_cases tor:g=1
  · subst g
    let e:=torusEmbedding
    exact WNPlane.no_plane m wp ⟨⟨j∘e.toFun,inj.comp e.injective,(congrArg j e.zero).trans j.map_one,
      fun x y=>(congrArg j (e.add x y)).trans (j.map_mul _ _)⟩⟩
  · exact WellNestedWordProblem.SurfaceSubgroup.no_embedding m wp g (by omega) ⟨j,j.map_one,j.map_mul⟩ inj
#print axioms Family.surface
#print axioms no_family
end WellNestedWordProblem.RelativeSurfaceMaps
