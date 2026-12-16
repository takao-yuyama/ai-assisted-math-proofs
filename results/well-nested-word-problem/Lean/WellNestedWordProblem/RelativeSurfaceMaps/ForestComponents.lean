import WNGraphPairOrbitFibers
import WNPlaneRootedTreeAction
import Mathlib.Combinatorics.SimpleGraph.Acyclic

namespace WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies
open Function WellNestedWordProblem.GraphPair.Whitehead.BoundaryCut
variable {G X:Type} [Group G] [MulAction G X] (D:SimpleGraph X) (pres:WNPlane.TreeAction.Preserves G D)

def graphMove (g:G):D→g D where
  toFun x:=g•x
  map_rel':=pres g

@[instance_reducible] def partAction:MulAction G D.ConnectedComponent where
  smul g c:=c.map (graphMove D pres g)
  one_smul c:=c.ind (fun x=>by change D.connectedComponentMk ((1:G)•x)=_;rw [one_smul])
  mul_smul g h c:=c.ind (fun x=>by change D.connectedComponentMk ((g*h)•x)=D.connectedComponentMk (g•h•x);rw [mul_smul])

theorem vertex_moves (g:G) (x:X):
    let _:=partAction D pres
    D.connectedComponentMk (g•x)=g•D.connectedComponentMk x:=rfl

/-- The stabilizer of a connected piece acts on its actual vertices.
Its vertex stabilizers map onto the full ambient vertex stabilizers,
and its vertex-orbit set injects into the ambient one. -/
theorem full_vertex_groups (c:D.ConnectedComponent):
    let _:=partAction D pres
    let K:=MulAction.stabilizer G c
    ∃inst:MulAction K c, let _:=inst
      (∀v:c,(MulAction.stabilizer K v).map K.subtype=MulAction.stabilizer G v.val) ∧
      Nonempty (MulAction.orbitRel.Quotient K c ↪ MulAction.orbitRel.Quotient G X) ∧
      WNPlane.TreeAction.Preserves K c.toSimpleGraph:=by
  let _:=partAction D pres
  let K:=MulAction.stabilizer G c
  let act:MulAction K c:=fiberAction D.connectedComponentMk (vertex_moves D pres) c
  refine ⟨act,?_,fiber_orbits_inject D.connectedComponentMk (vertex_moves D pres) c,?_⟩
  · intro v
    ext g
    constructor
    · rintro ⟨h,eq,rfl⟩;exact congrArg Subtype.val (show act.smul h v=v from eq)
    · intro fixed
      have keep:g•c=c:=by
        rw [←show D.connectedComponentMk v.val=c from v.property,←vertex_moves]
        exact congrArg D.connectedComponentMk fixed
      exact ⟨⟨g,keep⟩,Subtype.ext fixed,rfl⟩
  · intro g v w adj
    exact pres (g:G) adj

theorem component_tree (T:SimpleGraph X) (tree:T.IsTree) (subset:D≤T) (c:D.ConnectedComponent):
    c.toSimpleGraph.IsTree:=by
  have acyclic:D.IsAcyclic:=tree.isAcyclic.comap (SimpleGraph.Hom.ofLE subset) injective_id
  exact acyclic.isTree_connectedComponent c

#print axioms full_vertex_groups
#print axioms component_tree
end WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies
