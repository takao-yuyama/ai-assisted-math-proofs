import WellNestedWordProblem.CubicalGeometry.ActualOrbitActions
import WellNestedWordProblem.CubicalGeometry.LinkGerms
import WellNestedWordProblem.CubicalGeometry.LinkFiniteBalls
import WellNestedWordProblem.CubicalGeometry.HeightOneEmbeddedCells

/-! The actual orbit graph of the filled vertex set is locally finite,
with finite vertex stabilizers, finite balls, and no collapsed edges. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter
open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling (Orbit vertex quotientGraph)
open Classical
attribute [local instance] Electric.Combing.toGroup
variable {G Q:Type} [GroupLaw G] [Group Q] {seeds:List (Set G)}

def vertexGraph (seeds:List (Set G)):SimpleGraph (Vertices seeds):=(dualGraph seeds).comap Subtype.val

theorem vertex_good (x:Vertices seeds):Good {x.val}:=by
  classical
  constructor
  · refine ⟨x.val,by simp,∅,by simp,?_,?_⟩
    · intro S hs
      have h:S=∅:=Finset.Subset.antisymm hs (Finset.empty_subset _)
      subst S
      exact ⟨x.val,by simp,by simp [flipChoice]⟩
    · intro v hv
      obtain rfl:=Finset.mem_singleton.mp hv
      exact ⟨∅,Finset.Subset.rfl,by simp [flipChoice]⟩
  · intro v hv
    exact Finset.mem_singleton.mp hv ▸ x.property

theorem projected_vertex_graph (disc:Discrete seeds) (L:LocalFamily seeds) (π:G→*Q)
    (sur:Function.Surjective π) (fin:∀c:Finset (Orientation seeds),Good c → Finite ((stabilizer c).map π))
    (embed:CellsEmbedded seeds π.ker) :
    letI:=vertexAction disc
    let Y:=quotientGraph π.ker (vertexGraph seeds)
    ∃_:MulAction Q (Orbit π.ker (Vertices seeds)),
      (∀(g:G) (v:Vertices seeds),π g • vertex π.ker v=vertex π.ker (g•v)) ∧
      (∀u:Orbit π.ker (Vertices seeds),Finite (MulAction.stabilizer Q u)) ∧
      (∀{x y:Vertices seeds},(vertexGraph seeds).Adj x y → vertex π.ker x≠vertex π.ker y) ∧
      (∀u n,(WellNestedWordProblem.CubicalGeometry.LinkOrbit.ball Y u n).Finite):=by
  classical
  letI:=vertexAction disc
  letI:=germAction disc
  letI:=WellNestedWordProblem.CubicalGeometry.OrbitActions.induced (X:=Vertices seeds) π sur
  let Y:=quotientGraph π.ker (vertexGraph seeds)
  have fixes (x:Vertices seeds):MulAction.stabilizer G x=stabilizer {x.val}:=by
    ext g
    rw [preserves_iff,MulAction.mem_stabilizer_iff,Finset.image_singleton,Finset.singleton_inj]
    exact Subtype.ext_iff
  have small (u:Orbit π.ker (Vertices seeds)):Finite (MulAction.stabilizer Q u):=by
    induction u using Quotient.inductionOn with
    | h x=>
      change Finite (MulAction.stabilizer Q (vertex π.ker x))
      rw [WellNestedWordProblem.CubicalGeometry.OrbitActions.stabilizer π sur,fixes]
      exact fin _ (vertex_good x)
  refine ⟨inferInstance,WellNestedWordProblem.CubicalGeometry.OrbitActions.move π sur,small,?_,?_⟩
  · intro x y edge eq
    obtain ⟨n,hn⟩:=Quotient.exact eq
    have same:translateChoice n.val y.val=x.val:=congrArg Subtype.val (show n.val•y=x from hn)
    have good:Good {x.val,y.val}:=⟨edge_cell edge,fun v hv=>by
      rcases (show v=x.val ∨ v=y.val by simpa using hv) with rfl|rfl
      exact x.property
      exact y.property⟩
    exact edge.ne (Subtype.ext (embed _ good _ (by simp) _ (by simp) n.val n.property same).symm)
  · obtain ⟨R,hits,_⟩:=germ_orbits disc L
    let record (a:Germ seeds):= (vertex π.ker a.base,vertex π.ker a.tip)
    let F:=R.image record
    have cover (u v) (uv:Y.Adj u v): ∃h:Q,(h•u,h•v)∈F:=by
      obtain ⟨_,x,y,edge,rfl,rfl⟩:=(SimpleGraph.map_adj' ..).mp uv
      let a:Germ seeds:=⟨x,y,edge⟩
      obtain ⟨g,inside⟩:=hits a
      refine ⟨π g,Finset.mem_image.mpr ⟨g•a,inside,?_⟩⟩
      exact Prod.ext (WellNestedWordProblem.CubicalGeometry.OrbitActions.move π sur g x).symm (WellNestedWordProblem.CubicalGeometry.OrbitActions.move π sur g y).symm
    exact WellNestedWordProblem.CubicalGeometry.LinkOrbit.finite_ball Y (fun u=>WellNestedWordProblem.CubicalGeometry.LinkOrbit.finite_neighbors Y F cover u (small u))

#print axioms projected_vertex_graph
end WellNestedWordProblem.Geometry.Walls.CubicalCenter
