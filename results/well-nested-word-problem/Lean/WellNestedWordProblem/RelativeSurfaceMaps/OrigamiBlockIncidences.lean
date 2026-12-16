import WellNestedWordProblem.RelativeSurfaceMaps.BipartiteRestriction
import WellNestedWordProblem.RelativeSurfaceMaps.OrigamiQuotient

/-! The incidence diagrams over each vertex of an origami quotient. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.Origami

open SimpleGraph WellNestedWordProblem.GraphPair.Whitehead WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Spanning

variable {I E : Type} {w : Multiword I E} {H : PeripheralGraph w} (A : Origami H)

abbrev BlockVertex (c : A.VertexComponent) := {v : H.V // A.vertexComponent v = c}

abbrev BlockDart (c : A.VertexComponent) :=
  {d : Lit H.E' // A.vertexComponent (initialEnd H.src H.dst d) = c}

def openOrigin (global : A.Global) (o : A.Open) : A.VertexComponent :=
  A.quotientOrigin global (A.edgeIncidence.leftComponent o)

def closedOrigin (q : A.Closed) : A.VertexComponent := A.vertexIncidence.rightComponent q

theorem openOrigin_class (global : A.Global) (d : Lit H.E') :
    A.openOrigin global (A.openClass d) = A.vertexComponent (initialEnd H.src H.dst d) :=
  A.quotientOrigin_mk global d

theorem closedOrigin_class (d : Lit H.E') :
    A.closedOrigin (A.closedClass d) = A.vertexComponent (initialEnd H.src H.dst d) :=
  (A.vertexIncidence.edge_component d).symm

abbrev BlockOpen (global : A.Global) (c : A.VertexComponent) := {o : A.Open // A.openOrigin global o = c}
abbrev BlockClosed (c : A.VertexComponent) := {q : A.Closed // A.closedOrigin q = c}

/-- The vertex diagram of the induced block. Its edges are actual
darts based over the single quotient vertex. -/
def blockVertexIncidence (c : A.VertexComponent) :
    BipartiteIncidence (A.BlockVertex c) (A.BlockClosed c) (A.BlockDart c) :=
  A.vertexIncidence.restrict A.vertexComponent A.closedOrigin A.vertexIncidence.edge_component c

/-- The edge diagram of the induced block. It keeps both origami
classes of every dart based over the chosen vertex. -/
def blockEdgeIncidence (global : A.Global) (c : A.VertexComponent) :
    BipartiteIncidence (A.BlockOpen global c) (A.BlockClosed c) (A.BlockDart c) where
  left d := ⟨A.openClass d.val, (A.openOrigin_class global d.val).trans d.property⟩
  right := (A.blockVertexIncidence c).right

private theorem open_closed_incident (global : A.Global) (d : Lit H.E') :
    A.openOrigin global (A.edgeIncidence.left d) = A.closedOrigin (A.edgeIncidence.right d) :=
  (A.openOrigin_class global d).trans (A.vertexIncidence.edge_component d)

private def restrictedDarts (global : A.Global) (c : A.VertexComponent) :
    A.BlockDart c ≃ {d : Lit H.E' // A.openOrigin global (A.edgeIncidence.left d) = c} :=
  Equiv.subtypeEquiv (Equiv.refl _) (fun d => by
    change A.vertexComponent (initialEnd H.src H.dst d) = c ↔ A.openOrigin global (A.openClass d) = c
    rw [A.openOrigin_class])

private def blockRestrictMap (global : A.Global) (c : A.VertexComponent) :
    BipartiteIncidence.Map (A.blockEdgeIncidence global c)
      (A.edgeIncidence.restrict (A.openOrigin global) A.closedOrigin (A.open_closed_incident global) c) where
  left := id
  right := id
  edge := A.restrictedDarts global c
  left_edge _ := rfl
  right_edge _ := rfl

private def blockUnrestrictMap (global : A.Global) (c : A.VertexComponent) :
    BipartiteIncidence.Map
      (A.edgeIncidence.restrict (A.openOrigin global) A.closedOrigin (A.open_closed_incident global) c)
      (A.blockEdgeIncidence global c) where
  left := id
  right := id
  edge := (A.restrictedDarts global c).symm
  left_edge _ := rfl
  right_edge _ := rfl

theorem block_vertex_tree (essential : A.Essential) (c : A.VertexComponent) :
    (A.blockVertexIncidence c).graph.IsTree :=
  A.vertexIncidence.component_restrict_tree essential.vertexForest c

theorem block_edge_forest (essential : A.Essential) (c : A.VertexComponent) :
    (A.blockEdgeIncidence (A.global_of_local essential.local_consistency) c).IsForest := by
  let global := A.global_of_local essential.local_consistency
  let F := A.blockRestrictMap global c
  have forest := A.edgeIncidence.restrict_forest (A.openOrigin global) A.closedOrigin
    (A.open_closed_incident global) essential.edgeForest c
  have injective : Function.Injective F.hom := by
    intro x y eq
    change Sum.map id id x = Sum.map id id y at eq
    simpa using eq
  refine ⟨forest.acyclic.comap F.hom injective, ?_⟩
  intro a b eq
  apply (A.restrictedDarts global c).injective
  apply forest.uniqueEdge
  exact Prod.ext ((F.left_edge a).symm.trans ((congrArg F.left (congrArg Prod.fst eq)).trans (F.left_edge b)))
    ((F.right_edge a).symm.trans ((congrArg F.right (congrArg Prod.snd eq)).trans (F.right_edge b)))

theorem block_vertex_local (essential : A.Essential) (c : A.VertexComponent)
    (e a b : A.BlockDart c) (first : A.openSetoid.r e.val a.val) (second : A.openSetoid.r e.val b.val) :
    ((A.blockVertexIncidence c).without e).graph.Reachable
      (.inl ((A.blockVertexIncidence c).left a)) (.inl ((A.blockVertexIncidence c).left b)) :=
  A.vertexIncidence.restrict_without_reachable A.vertexComponent A.closedOrigin
    A.vertexIncidence.edge_component c e
    (ConnectedComponent.exact (essential.local_consistency e.val a.val b.val first second))

theorem block_open_surjective (global : A.Global) (c : A.VertexComponent) :
    Function.Surjective (A.blockEdgeIncidence global c).left := by
  intro o
  obtain ⟨d, eq⟩ := A.openClass_surjective o.val
  refine ⟨⟨d, (A.openOrigin_class global d).symm.trans ((congrArg (A.openOrigin global) eq).trans o.property)⟩, ?_⟩
  exact Subtype.ext eq

theorem block_closed_surjective (c : A.VertexComponent) :
    Function.Surjective (A.blockVertexIncidence c).right := by
  intro o
  obtain ⟨d, eq⟩ := A.closedClass_surjective o.val
  refine ⟨⟨d, (A.closedOrigin_class d).symm.trans ((congrArg A.closedOrigin eq).trans o.property)⟩, ?_⟩
  exact Subtype.ext eq

def blockEdgeComponent (global : A.Global) (c : A.VertexComponent) (d : A.BlockDart c) :
    (A.blockEdgeIncidence global c).Component :=
  (A.blockEdgeIncidence global c).leftComponent ((A.blockEdgeIncidence global c).left d)

theorem blockEdgeComponent_surjective (global : A.Global) (c : A.VertexComponent) :
    Function.Surjective (A.blockEdgeComponent global c) :=
  ((A.blockEdgeIncidence global c).leftComponent_surjective (A.block_closed_surjective c)).comp
    (A.block_open_surjective global c)

theorem blockEdgeComponent_eq_iff (global : A.Global) (c : A.VertexComponent) (a b : A.BlockDart c) :
    A.blockEdgeComponent global c a = A.blockEdgeComponent global c b ↔
      A.edgeComponent a.val = A.edgeComponent b.val := by
  let B := A.edgeIncidence
  let U := A.blockEdgeIncidence global c
  let R := B.restrict (A.openOrigin global) A.closedOrigin (A.open_closed_incident global) c
  let there := A.blockRestrictMap global c
  let back := A.blockUnrestrictMap global c
  let u : A.BlockOpen global c ⊕ A.BlockClosed c := .inl (U.left a)
  let v : A.BlockOpen global c ⊕ A.BlockClosed c := .inl (U.left b)
  have same := B.restrict_reachable_iff (A.openOrigin global) A.closedOrigin
    (A.open_closed_incident global) c (u := u) (v := v)
  constructor
  · intro eq
    have path := (ConnectedComponent.exact eq).map there.hom
    change R.graph.Reachable u v at path
    exact ConnectedComponent.sound (same.mp path)
  · intro eq
    have path := (same.mpr (ConnectedComponent.exact eq)).map back.hom
    exact ConnectedComponent.sound path

/-- The edge components of the block are precisely the oriented
quotient edges based at that quotient vertex. -/
noncomputable def blockEdgeComponents (global : A.Global) (c : A.VertexComponent) :
    (A.blockEdgeIncidence global c).Component ≃ {e : A.EdgeComponent // A.quotientOrigin global e = c} := by
  let B := A.blockEdgeIncidence global c
  let emb := (A.edgeIncidence.restrictMap (A.openOrigin global) A.closedOrigin
    (A.open_closed_incident global) c).componentMap ∘ (A.blockRestrictMap global c).componentMap
  have image (d : A.BlockDart c) : emb (A.blockEdgeComponent global c d) = A.edgeComponent d.val := rfl
  have atOrigin (x : B.Component) : A.quotientOrigin global (emb x) = c := by
    obtain ⟨d,rfl⟩ := A.blockEdgeComponent_surjective global c x
    exact (congrArg (A.quotientOrigin global) (image d)).trans
      ((A.quotientOrigin_mk global d.val).trans d.property)
  let assign (x : B.Component) : {e : A.EdgeComponent // A.quotientOrigin global e = c} := ⟨emb x, atOrigin x⟩
  refine Equiv.ofBijective assign ⟨?_, ?_⟩
  · intro x y same
    obtain ⟨a,rfl⟩ := A.blockEdgeComponent_surjective global c x
    obtain ⟨b,rfl⟩ := A.blockEdgeComponent_surjective global c y
    exact (A.blockEdgeComponent_eq_iff global c a b).mpr (congrArg Subtype.val same)
  · intro e
    obtain ⟨d,eq⟩ := A.edgeComponent_surjective e.val
    let a : A.BlockDart c := ⟨d,(A.quotientOrigin_mk global d).symm.trans
      ((congrArg (A.quotientOrigin global) eq).trans e.property)⟩
    exact ⟨A.blockEdgeComponent global c a, Subtype.ext eq⟩

end WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.Origami

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.Origami.block_edge_forest
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.Origami.block_vertex_local
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.Origami.blockEdgeComponents
