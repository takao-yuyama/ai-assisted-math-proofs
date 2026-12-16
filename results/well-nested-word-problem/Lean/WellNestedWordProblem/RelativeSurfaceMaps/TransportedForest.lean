import WellNestedWordProblem.RelativeSurfaceMaps.InducedLocalTrees
import WellNestedWordProblem.RelativeSurfaceMaps.LocalReplacement
namespace WellNestedWordProblem.RelativeSurfaceMaps.InducedTrees
open MullerSchupp.GroupTree WellNestedWordProblem.Geometry.TreeSplitting WNPlane WellNestedWordProblem.BassSerre WNPlane.FreeFactors
attribute [local instance] WNPlane.projectInstance
variable {G V:Type} [Group G] {t:Rooted V} {a:Action G V t} (d:Domain a)
variable (W:Orbit a→Type) (s:∀q,Rooted (W q)) (b:∀q,Action (Fix a (d.point q)) (W q) (s q))
noncomputable def fiberGraph (v:V):SimpleGraph (Fiber W v):=(graph (s (orbitOf a v))).comap (chart W v)
theorem fiber_tree (v:V):(fiberGraph W s v).IsTree:=
  (SimpleGraph.Iso.comap (chart W v) (graph (s _))).isTree_iff.mpr (is_tree _)

private theorem cast_edge {i j:Orbit a} (eq:i=j) {x y:W i} (step:(s i).Adj x y):
    (s j).Adj (cast (congrArg W eq) x) (cast (congrArg W eq) y):=by subst j;exact step

theorem internal_move (g:G) (x y:Σv,Fiber W v) (edge:LocalReplacement.Internal (Fiber W) (fiberGraph W s) x y):
    let _:=bundleAction d W s b
    LocalReplacement.Internal (Fiber W) (fiberGraph W s) (g•x) (g•y):=by
  let _:=bundleAction d W s b
  obtain ⟨v,x,y,edge,rfl,rfl⟩:=edge
  obtain ⟨u,rfl⟩:=(chart W v).symm.surjective x
  obtain ⟨w,rfl⟩:=(chart W v).symm.surjective y
  have adj:(s (orbitOf a v)).Adj u w:=edge
  let p (z:W (orbitOf a v)):Point W:=⟨v,orbitOf a v,z,rfl⟩
  let image_ (z:W (orbitOf a v)):Fiber W (a.act g v):=⟨move d W s b g (p z),rfl⟩
  refine ⟨a.act g v,image_ u,image_ w,?_,rfl,rfl⟩
  let k:=localElement d W g (p u)
  have moved: (s (orbitOf a v)).Adj ((b _).act k u) ((b _).act k w):=(b _).edge k adj
  exact cast_edge W s (orbit_act a g v).symm moved

#print axioms fiber_tree
#print axioms internal_move
end WellNestedWordProblem.RelativeSurfaceMaps.InducedTrees
