import WellNestedWordProblem.MalnormalSpecialQuotients.OneEdgeLayer
import WellNestedWordProblem.MalnormalSpecialQuotients.ForestEdgeOrbits
import WellNestedWordProblem.RelativeSurfaceMaps.RetainedSubtree
import WellNestedWordProblem.RelativeSurfaceMaps.PhysicalForest

/-! The vertex groups of the one-edge layer are exactly the stabilizers
of the connected components of the invariant contracted forest. -/
namespace WellNestedWordProblem.RelativeSurfaceMaps.TreeContraction

open MullerSchupp.GroupTree MullerSchupp.GroupTreeSubdivision SimpleGraph
open WellNestedWordProblem.BassSerre WNPlane.FreeFactors WNPlane.TreeAction
open WellNestedWordProblem.Geometry.TreeSplitting WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies
attribute [local instance] WNPlane.projectInstance
noncomputable section

variable {G V : Type} [Group G] {t : Rooted V} (a : Action G V t) (chosen : Upper t)

abbrev layerForest := contractedGraph t (outsideEdgeOrbit a chosen)

theorem layer_forest_moves :
    letI := vertexMulAction a
    Preserves G (layerForest a chosen) := by
  intro g _ _ ed
  obtain ⟨e,ends,inside⟩ := ed
  exact ⟨moveEdge a g e,move_ends a g ends,outside_edge_orbit_invariant a chosen g e inside⟩

theorem chosen_not_in_layer_forest : ¬(layerForest a chosen).Adj chosen.val (t.parent chosen.val) := by
  rintro ⟨e,ends,removed⟩
  have eq : e=chosen := ends_unique t ends (.inl ⟨rfl,rfl⟩)
  exact chosen_edge_retained a chosen (eq ▸ removed)

abbrev layerGraph := graph (edgeLayer a chosen)

@[instance_reducible] def layerGraphAction : MulAction G (Vertex t (outsideEdgeOrbit a chosen)) :=
  vertexMulAction (edgeLayerAction a chosen)

theorem layer_graph_moves :
    letI := layerGraphAction a chosen
    Preserves G (layerGraph a chosen) := fun g _ _ edge => (edgeLayerAction a chosen).edge g edge

theorem layer_without_inversions (safe : NoInversion a) :
    letI := layerGraphAction a chosen
    WithoutInversions G (layerGraph a chosen) := fun g _ _ =>
  fun ed => layer_no_inversion a chosen safe g _ _ ed

theorem layer_one_geometric_edge_orbit :
    letI := layerGraphAction a chosen
    ∃ u v, (layerGraph a chosen).Adj u v ∧
      ∀ x y, (layerGraph a chosen).Adj x y →
        ∃ g : G, (g • u=x ∧ g • v=y) ∨ (g • u=y ∧ g • v=x) := by
  let _ := layerGraphAction a chosen
  let D := edgeLayer a chosen
  let b := edgeLayerAction a chosen
  let r := layerRepresentative a chosen
  refine ⟨r.val,D.parent r.val,.inl ⟨r.property,rfl⟩,?_⟩
  intro x y ed
  obtain ⟨e,ends⟩ := endpoints D ed
  obtain ⟨g,read⟩ := one_edge_orbit_in_layer a chosen e
  refine ⟨g,?_⟩
  have there := moveEdge_spec b g r
  rw [read] at there
  rcases there with ⟨p,q⟩|⟨p,q⟩ <;>
    rcases ends with ⟨l,h⟩|⟨l,h⟩
  · exact Or.inl ⟨p.symm.trans l,q.symm.trans h⟩
  · exact Or.inr ⟨p.symm.trans l,q.symm.trans h⟩
  · exact Or.inr ⟨q.symm.trans h,p.symm.trans l⟩
  · exact Or.inl ⟨q.symm.trans h,p.symm.trans l⟩

theorem layer_cocompact
    (compact : letI := vertexMulAction a; Cocompact (A := G) (graph t)) :
    letI := layerGraphAction a chosen
    Cocompact (A := G) (layerGraph a chosen) := by
  classical
  let _ := layerGraphAction a chosen
  let p := project t (outsideEdgeOrbit a chosen)
  obtain ⟨⟨S,meets⟩,_,_⟩ := compact
  obtain ⟨u,v,_,oneOrbit⟩ := layer_one_geometric_edge_orbit a chosen
  refine ⟨⟨S.image p,?_⟩,{(u,v),(v,u)},?_⟩
  · intro w
    obtain ⟨g,member⟩ := meets w.val
    refine ⟨g,?_⟩
    have img := Finset.mem_image_of_mem p member
    change p (a.act g w.val)∈S.image p at img
    have value : p w.val=w := project_retained t (outsideEdgeOrbit a chosen) w
    change (edgeLayerAction a chosen).act g w∈S.image p
    rw [←value,project_equivariant]
    exact img
  · intro x y e
    obtain ⟨g,target⟩ := oneOrbit x y e
    refine ⟨g⁻¹,?_⟩
    rcases target with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp

theorem layer_project_eq_component {x y : V} :
    project t (outsideEdgeOrbit a chosen) x=project t (outsideEdgeOrbit a chosen) y ↔
      (layerForest a chosen).connectedComponentMk x=(layerForest a chosen).connectedComponentMk y := by
  refine ⟨fun eq => ConnectedComponent.sound (reachable_contract t _ eq),fun eq => ?_⟩
  apply (project_eq_iff t _).mpr
  obtain ⟨walk⟩ := ConnectedComponent.exact eq
  clear eq
  induction walk with
  | nil => exact .refl _
  | cons e p ih => exact .trans _ _ _ (.rel _ _ e) ih

theorem layer_vertex_stabilizer (w : Vertex t (outsideEdgeOrbit a chosen)) :
    letI := vertexMulAction a
    Fix (edgeLayerAction a chosen) w =
      PartGroup (layer_forest_moves a chosen) ((layerForest a chosen).connectedComponentMk w.val) := by
  let _ := vertexMulAction a
  let C := outsideEdgeOrbit a chosen
  let F := layerForest a chosen
  let _ := partAction F (layer_forest_moves a chosen)
  let x := w.val
  have pv : project t C x=w := project_retained t C w
  ext g
  change (edgeLayerAction a chosen).act g w=w ↔
    g • F.connectedComponentMk x=F.connectedComponentMk x
  rw [←vertex_moves]
  change (edgeLayerAction a chosen).act g w=w ↔ F.connectedComponentMk (a.act g x)=F.connectedComponentMk x
  rw [←layer_project_eq_component a chosen,←project_equivariant t C a (outside_edge_orbit_invariant a chosen),pv]

end
end WellNestedWordProblem.RelativeSurfaceMaps.TreeContraction

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.TreeContraction.layer_one_geometric_edge_orbit
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.TreeContraction.layer_vertex_stabilizer
