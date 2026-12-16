import WNSurfaceGraphCoveredSewing
import WNSurfaceGraphSewnStars
namespace WellNestedWordProblem.SurfaceGraph.Sewing
open WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Spanning WellNestedWordProblem.SurfaceOrientation WellNestedWordProblem.SurfaceMCFG Cayley
open WellNestedMCFG MullerSchupp.GrammarDifferences TreeAdjoiningLanguages.MonoidWordMarking MullerSchupp.GroupTree
attribute [local instance] WNPlane.projectInstance
variable {I E H U T:Type} {X:I→Type} [Group H] {ev:T→H} {t:Rooted U}
variable [Fintype E] [Finite (Vert X)] (D:Datum X E) (ls:List E) (no:ls.Nodup) (all:∀e,e∈ls)
variable (a:Action H U t) (φ:Core D ls→*H) (site:I→U)

include no in
/-- A folded-edge-free immersion of a nonempty sewing of quadratic
peripheral families into a group with well-nested word problem cannot
have all its edge groups infinite and its root vertex group faithful. -/
theorem excluded_immersion (m:Marking ev) (wp:IsWellNestedMCFL {w | read ev w=1}) (oneEdge:E)
    (quad:Quadratic (vertexWords D ls))
    (live:∀e,¬IsOfFinOrder (φ (value ((names D ls all).vertex (D.src e)) (D.front e))))
    (root:site D.tree.tree.root=t.root)
    (faithful:Function.Injective (φ.comp (FreeGroup.lift ((names D ls all).vertex D.tree.tree.root))))
    (fixed:∀v (k:(diagram D ls all).localGroup v),a.act (φ (k:Core D ls)) (site v)=site v)
    (adj:∀{v w:I} (e:Arrow D v w),t.Adj (site v) (a.act (φ ((diagram D ls all).jump e)) (site w)))
    (stars:StarCondition D ls all a φ site) : False := by
  let real := targetOfStars D ls all a φ site fixed adj stars
  have inj:=immersed D ls all φ real root faithful
  have never (e:E) : ¬IsOfFinOrder (value ((names D ls all).vertex (D.src e)) (D.front e)) := by
    intro torsion; obtain ⟨k,pos,pow⟩:=torsion.exists_pow_eq_one
    exact live e (isOfFinOrder_iff_pow_eq_one.mpr ⟨k,pos,by rw [←map_pow,pow,map_one]⟩)
  obtain ⟨g,pos,f,fn⟩:=sewn_surface D ls no all oneEdge (total_quadratic D _ ls no quad) never
  let j:=φ.comp f
  have ji:Function.Injective j := inj.comp fn
  by_cases torus:g=1
  · subst g; let plane:=torusEmbedding
    exact WNPlane.no_plane m wp ⟨⟨j∘plane.toFun,ji.comp plane.injective,
      (congrArg j plane.zero).trans j.map_one,fun x y=>(congrArg j (plane.add x y)).trans (j.map_mul _ _)⟩⟩
  · exact WellNestedWordProblem.SurfaceSubgroup.no_embedding m wp g (by omega) ⟨j,j.map_one,j.map_mul⟩ ji

#print axioms excluded_immersion
end WellNestedWordProblem.SurfaceGraph.Sewing
