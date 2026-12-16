import WellNestedWordProblem.RelativeSurfaceMaps.OpenQuadraticBasis
import WNPlaneCommensurator
import WNFreeIndex
import WNSufficiency
namespace WellNestedWordProblem.SurfaceGraph.Polygon.Open
open WellNestedWordProblem.SurfaceOrientation WellNestedWordProblem.SurfaceMCFG Cayley WellNestedMCFG TreeAdjoiningLanguages.MonoidWordMarking MullerSchupp.GrammarDifferences
attribute [local instance] WNPlane.projectInstance
variable {G T:Type} [Group G] {ev:T→G}

theorem excludes_marked (m:Marking ev) (wp:IsWellNestedMCFL {w|read ev w=1}):Excludes G:=by
  intro g pos f inj
  by_cases tor:g=1
  · subst g
    let e:=torusEmbedding
    exact WNPlane.no_plane m wp ⟨⟨f∘e.toFun,inj.comp e.injective,(congrArg f e.zero).trans f.map_one,
      fun x y=>(congrArg f (e.add x y)).trans (f.map_mul _ _)⟩⟩
  · exact WellNestedWordProblem.SurfaceSubgroup.no_embedding m wp g (by omega) ⟨f,f.map_one,f.map_mul⟩ inj

theorem excludes_free (G:Type) [Group G] [IsFreeGroup G] [Group.FG G]:Excludes G:=by
  obtain ⟨T,ev,⟨m⟩⟩:=WNPlane.fg_marking G
  let f:=(IsFreeGroup.toFreeGroup G).symm
  have idx:f.toMonoidHom.range.FiniteIndex:=by
    rw [MonoidHom.range_eq_top.mpr f.surjective];infer_instance
  exact excludes_marked m (WellNestedWordProblem.Sufficiency.isWellNestedMCFL_of_isVirtuallyFree m (WellNestedWordProblem.FreeIndex.of_free_embedding f.toMonoidHom f.injective idx))
#print axioms excludes_free
end WellNestedWordProblem.SurfaceGraph.Polygon.Open
