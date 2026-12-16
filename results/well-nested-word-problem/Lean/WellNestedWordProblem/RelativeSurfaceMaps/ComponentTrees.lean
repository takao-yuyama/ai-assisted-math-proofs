import WellNestedWordProblem.RelativeSurfaceMaps.MatchedForest
import WellNestedWordProblem.RelativeSurfaceMaps.ComponentOrbits

/-! The actual rooted action on a component of the copied forest.
Its inclusions keep the original vertex and edge groups. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies.Placement

open Function MullerSchupp.GroupTree WellNestedWordProblem.BassSerre WNPlane.FreeFactors WellNestedWordProblem.GraphPair.Whitehead.BoundaryCut
attribute [local instance] WNPlane.projectInstance

noncomputable section

variable {G V : Type} [Group G] {t : Rooted V} {a : Action G V t}
variable {d : Domain a} {M : PartialMatching d} (B : Placement M)

abbrev Components := B.forest.ConnectedComponent

@[instance_reducible] def componentAction : MulAction G B.Components :=
  letI := B.vertexAction
  partAction B.forest B.forest_preserves

abbrev ComponentGroup (c : B.Components) : Subgroup G :=
  letI := B.componentAction
  MulAction.stabilizer G c

theorem component_mk_move (g : G) (v : B.Vertices) :
    letI := B.vertexAction
    letI := B.componentAction
    B.forest.connectedComponentMk (g • v) = g • B.forest.connectedComponentMk v := rfl

@[instance_reducible] def componentVertexAction (c : B.Components) : MulAction (B.ComponentGroup c) c :=
  letI := B.vertexAction
  letI := B.componentAction
  fiberAction B.forest.connectedComponentMk B.component_mk_move c

variable (c : B.Components)

abbrev baseVertex (v : c) : V := v.val.val.2

def componentHom : c.toSimpleGraph →g WellNestedWordProblem.Geometry.TreeSplitting.graph t where
  toFun := B.baseVertex c
  map_rel' := fun {v w} adj => B.lifted_le v.val.val.1
    (show (B.lifted v.val.val.1).Adj v.val.val.2 w.val.val.2 from adj.2)

theorem componentHom_injective : Injective (B.componentHom c) := by
  let _ := vertexMulAction a
  intro v w eq
  have reach := SimpleGraph.ConnectedComponent.exact (v.property.trans w.property.symm)
  have sheets := retained_reachable_on_sheet B.frame B.keep B.lifted reach
  exact Subtype.ext (Subtype.ext (Prod.ext sheets eq))

theorem component_isTree : c.toSimpleGraph.IsTree :=
  ⟨c.connected_toSimpleGraph, (WellNestedWordProblem.Geometry.TreeSplitting.is_tree t).isAcyclic.comap
    (B.componentHom c) (B.componentHom_injective c)⟩

abbrev componentRoot : c := ⟨c.nonempty_supp.choose, c.nonempty_supp.choose_spec⟩

def componentTree : Rooted c :=
  WNPlane.TreeAction.rooted (B.component_isTree c) (B.componentRoot c)

theorem component_adj (v w : c) : (B.componentTree c).Adj v w ↔ c.toSimpleGraph.Adj v w :=
  WNPlane.TreeAction.adjacency (B.component_isTree c) (B.componentRoot c) v w

def componentTreeAction : Action (B.ComponentGroup c) c (B.componentTree c) :=
  letI := B.componentVertexAction c
  WNPlane.TreeAction.action (B.component_isTree c) (B.componentRoot c)
    (fun g _ _ h => B.forest_preserves g.val h)

theorem component_no_inversion (no : NoInversion a) : NoInversion (B.componentTreeAction c) := by
  intro g v w adj across back
  have h := B.componentHom c |>.map_rel' ((B.component_adj c v w).mp adj)
  have eq₁ := congrArg (B.baseVertex c) across
  have eq₂ := congrArg (B.baseVertex c) back
  exact no g.val _ _ h eq₁ eq₂

abbrev componentDomain : Domain (B.componentTreeAction c) :=
  connectedDomain (B.componentTreeAction c)

/-- An original vertex stabilizer fixes the corresponding retained vertex,
including its sheet, and hence preserves its component. -/
theorem fixes_component (v : c) (g : G) (h : a.act g (B.baseVertex c v) = B.baseVertex c v) :
    g ∈ B.ComponentGroup c := by
  let _ := B.vertexAction
  let _ := B.componentAction
  have same : g • v.val = v.val :=
    Subtype.ext (Prod.ext (B.sheet_fixed (B.baseVertex c v) g h v.val.val.1) h)
  change g • c = c
  calc
    g • c = g • B.forest.connectedComponentMk v.val := congrArg (g • ·) v.property.symm
    _ = B.forest.connectedComponentMk (g • v.val) := (B.component_mk_move g v.val).symm
    _ = B.forest.connectedComponentMk v.val := congrArg B.forest.connectedComponentMk same
    _ = c := v.property

theorem component_vertex_fixed_iff (v : c) (g : B.ComponentGroup c) :
    (B.componentTreeAction c).act g v = v ↔ a.act g.val (B.baseVertex c v) = B.baseVertex c v := by
  constructor
  · exact congrArg (B.baseVertex c)
  · intro h
    exact Subtype.ext (Subtype.ext
      (Prod.ext (B.sheet_fixed (B.baseVertex c v) g.val h v.val.val.1) h))

/-- The inclusion of the component group identifies each vertex
stabilizer with the full stabilizer of the underlying vertex. -/
def componentVertexGroup (v : c) : Fix (B.componentTreeAction c) v ≃* Fix a (B.baseVertex c v) where
  toFun g := ⟨g.val.val, (B.component_vertex_fixed_iff c v g.val).mp g.property⟩
  invFun g := ⟨⟨g.val, B.fixes_component c v g.val g.property⟩, (B.component_vertex_fixed_iff c v _).mpr g.property⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl

def componentBaseEdge (e : Edge (B.componentTree c)) : Edge t :=
  ⟨B.baseVertex c e.src, B.baseVertex c e.dst,
    (B.componentHom c).map_rel' ((B.component_adj c e.src e.dst).mp e.edge)⟩

/-- The inclusion also identifies the pointwise stabilizer of every
retained edge with its original edge group. -/
def componentEdgeGroup (e : Edge (B.componentTree c)) :
    Rim (a := B.componentTreeAction c) e ≃* Rim (a := a) (B.componentBaseEdge c e) where
  toFun g := ⟨g.val.val, (B.component_vertex_fixed_iff c e.src g.val).mp g.property.1,
    (B.component_vertex_fixed_iff c e.dst g.val).mp g.property.2⟩
  invFun g :=
    let k : B.ComponentGroup c := ⟨g.val, B.fixes_component c e.src g.val g.property.1⟩
    ⟨k, (B.component_vertex_fixed_iff c e.src k).mpr g.property.1,
      (B.component_vertex_fixed_iff c e.dst k).mpr g.property.2⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl

def componentLocalVertexOrbits :
    letI := B.componentVertexAction c
    MulAction.orbitRel.Quotient (B.ComponentGroup c) c ≃ Orbit (B.componentTreeAction c) :=
  vertexClasses (B.componentTreeAction c)

abbrev ComponentOrbit :=
  letI := B.componentAction
  MulAction.orbitRel.Quotient G B.Components

/-- The vertex orbits in the actual connected components account for
each specified vertex copy exactly once. -/
def componentVertexOrbits :
    (Σ q : B.ComponentOrbit, Orbit (B.componentTreeAction q.out)) ≃ (Σ j, M.VertexCopy j) := by
  letI := B.vertexAction
  letI := B.componentAction
  let localOrbits := Equiv.sigmaCongrRight (fun q : B.ComponentOrbit => (B.componentLocalVertexOrbits q.out).symm)
  exact localOrbits.trans ((orbitFibers B.forest.connectedComponentMk B.component_mk_move).trans B.vertexOrbits.symm)

theorem finite_component_vertices [Finite (Orbit a)] [∀ q, Finite (M.VertexCopy q)] :
    Finite (Orbit (B.componentTreeAction c)) := by
  letI := B.vertexAction
  letI := B.componentAction
  letI := B.componentVertexAction c
  let _ : Finite (MulAction.orbitRel.Quotient G B.Vertices) :=
    Finite.of_injective B.vertexOrbits.symm B.vertexOrbits.symm.injective
  obtain ⟨f⟩ := fiber_orbits_inject B.forest.connectedComponentMk B.component_mk_move c
  exact Finite.of_injective (f ∘ (B.componentLocalVertexOrbits c).symm)
    (f.injective.comp (B.componentLocalVertexOrbits c).symm.injective)

theorem finite_component_orbits [Finite (Orbit a)] [∀ q, Finite (M.VertexCopy q)] :
    Finite B.ComponentOrbit := by
  have complete : Surjective (fun v : Σ q : B.ComponentOrbit, Orbit (B.componentTreeAction q.out) => v.1) :=
    fun q => ⟨⟨q, orbitOf _ (B.componentRoot q.out)⟩, rfl⟩
  let _ : Finite (Σ q : B.ComponentOrbit, Orbit (B.componentTreeAction q.out)) :=
    Finite.of_injective B.componentVertexOrbits B.componentVertexOrbits.injective
  exact Finite.of_surjective _ complete

end

end WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies.Placement

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies.Placement.component_isTree
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies.Placement.componentVertexGroup
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies.Placement.componentEdgeGroup
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies.Placement.componentVertexOrbits
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies.Placement.finite_component_orbits
