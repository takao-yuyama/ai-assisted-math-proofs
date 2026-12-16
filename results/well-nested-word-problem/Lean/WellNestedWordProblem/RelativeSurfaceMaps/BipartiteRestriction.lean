import WellNestedWordProblem.RelativeSurfaceMaps.BipartiteComponentMaps
import Mathlib.Logic.Equiv.Sum

/-! Restrictions of incidence diagrams which retain whole connected components. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.BipartiteIncidence

open SimpleGraph

variable {L R D X : Type} (B : BipartiteIncidence L R D)
variable (l : L → X) (r : R → X) (agree : ∀ d, l (B.left d) = r (B.right d))

/-- Retain the named edges in one fibre, with both types of vertices. -/
def restrict (c : X) :
    BipartiteIncidence {u : L // l u = c} {v : R // r v = c} {d : D // l (B.left d) = c} where
  left d := ⟨B.left d.val, d.property⟩
  right d := ⟨B.right d.val, (agree d.val).symm.trans d.property⟩

def restrictMap (c : X) : Map (B.restrict l r agree c) B where
  left := Subtype.val
  right := Subtype.val
  edge := Subtype.val
  left_edge _ := rfl
  right_edge _ := rfl

private def nodes (c : X) :
    ({a : L // l a = c} ⊕ {b : R // r b = c}) ≃ {v : L ⊕ R // Sum.elim l r v = c} :=
  (Equiv.subtypeSum (p := fun v => Sum.elim l r v = c)).symm

private theorem node_val (c : X) (v : {a : L // l a = c} ⊕ {b : R // r b = c}) :
    (B.restrictMap l r agree c).node v = (nodes l r c v).val := by
  cases v <;> rfl

private def induceToRestrict (c : X) :
    B.graph.induce {v | Sum.elim l r v = c} →g (B.restrict l r agree c).graph where
  toFun := (nodes l r c).symm
  map_rel' := by
    intro x y adj
    change B.graph.Adj x.val y.val at adj
    obtain ⟨ne,d,⟨one,two⟩ | ⟨one,two⟩⟩ := adj
    · let kept : {d : D // l (B.left d) = c} :=
        ⟨d,(congrArg (Sum.elim l r) one).trans x.property⟩
      refine ⟨fun h => ne (congrArg Subtype.val ((nodes l r c).symm.injective h)), kept, Or.inl ⟨?_,?_⟩⟩
      · exact (nodes l r c).injective ((Subtype.ext one).trans ((nodes l r c).apply_symm_apply x).symm)
      · exact (nodes l r c).injective ((Subtype.ext two).trans ((nodes l r c).apply_symm_apply y).symm)
    · let kept : {d : D // l (B.left d) = c} :=
        ⟨d,(congrArg (Sum.elim l r) one).trans y.property⟩
      refine ⟨fun h => ne (congrArg Subtype.val ((nodes l r c).symm.injective h)), kept, Or.inr ⟨?_,?_⟩⟩
      · exact (nodes l r c).injective ((Subtype.ext one).trans ((nodes l r c).apply_symm_apply y).symm)
      · exact (nodes l r c).injective ((Subtype.ext two).trans ((nodes l r c).apply_symm_apply x).symm)

/-- Connectivity inside the fibre is exactly connectivity of its nodes
in the whole graph. -/
theorem restrict_reachable_iff (c : X) {u v : {a : L // l a = c} ⊕ {b : R // r b = c}} :
    (B.restrict l r agree c).graph.Reachable u v ↔
      B.graph.Reachable ((B.restrictMap l r agree c).node u) ((B.restrictMap l r agree c).node v) := by
  constructor
  · intro path
    exact path.map (B.restrictMap l r agree c).hom
  · classical
    rw [B.node_val l r agree, B.node_val l r agree]
    rintro ⟨p⟩
    have inside (x : L ⊕ R) (used : x ∈ p.support) : x ∈ {v | Sum.elim l r v = c} := by
      have colour (z : L ⊕ R) :
          B.descend l r agree (B.graph.connectedComponentMk z) = Sum.elim l r z := by
        cases z <;> rfl
      have same := congrArg (B.descend l r agree) (ConnectedComponent.sound (p.takeUntil x used).reachable)
      rw [colour, colour] at same
      exact same.symm.trans (nodes l r c u).property
    have path := (p.induce {v | Sum.elim l r v = c} inside).reachable.map (B.induceToRestrict l r agree c)
    change (B.restrict l r agree c).graph.Reachable
      ((nodes l r c).symm (nodes l r c u)) ((nodes l r c).symm (nodes l r c v)) at path
    simpa only [Equiv.symm_apply_apply] using path

theorem restrict_forest (forest : B.IsForest) (c : X) : (B.restrict l r agree c).IsForest := by
  refine ⟨forest.acyclic.comap (B.restrictMap l r agree c).hom ?_, ?_⟩
  · intro a b eq
    change (B.restrictMap l r agree c).node a = (B.restrictMap l r agree c).node b at eq
    rw [B.node_val l r agree, B.node_val l r agree] at eq
    exact (nodes l r c).injective (Subtype.ext eq)
  · intro a b same
    apply Subtype.ext
    apply forest.uniqueEdge
    exact congrArg (fun q : {a : L // l a = c} × {b : R // r b = c} => (q.1.val,q.2.val)) same

private def restrictWithoutMap (c : X) (d : {d : D // l (B.left d) = c}) :
    Map ((B.without d.val).restrict l r (fun a => agree a.val) c) ((B.restrict l r agree c).without d) where
  left := id
  right := id
  edge a := ⟨⟨a.val.val,a.property⟩,fun h => a.val.property (congrArg Subtype.val h)⟩
  left_edge _ := rfl
  right_edge _ := rfl

/-- First deleting a physical edge and then restricting preserves a
walk whose endpoints are in the selected fibre. -/
theorem restrict_without_reachable (c : X) (d : {d : D // l (B.left d) = c})
    {u v : {a : L // l a = c} ⊕ {b : R // r b = c}}
    (path : (B.without d.val).graph.Reachable
      ((B.restrictMap l r agree c).node u) ((B.restrictMap l r agree c).node v)) :
    ((B.restrict l r agree c).without d).graph.Reachable u v := by
  have lifted := ((B.without d.val).restrict_reachable_iff l r (fun a => agree a.val) c (u := u) (v := v)).mpr path
  have image := lifted.map (B.restrictWithoutMap l r agree c d).hom
  change ((B.restrict l r agree c).without d).graph.Reachable (Sum.map id id u) (Sum.map id id v) at image
  simpa using image

theorem component_restrict_tree (forest : B.IsForest) (c : B.Component) :
    (B.restrict B.leftComponent B.rightComponent B.edge_component c).graph.IsTree := by
  refine ⟨?_, (B.restrict_forest B.leftComponent B.rightComponent B.edge_component forest c).acyclic⟩
  rw [SimpleGraph.connected_iff]
  constructor
  · intro u v
    apply (B.restrict_reachable_iff B.leftComponent B.rightComponent B.edge_component c).mpr
    apply ConnectedComponent.exact
    have inside (z : {a : L // B.leftComponent a = c} ⊕ {b : R // B.rightComponent b = c}) :
        B.graph.connectedComponentMk
          ((B.restrictMap B.leftComponent B.rightComponent B.edge_component c).node z) = c := by
      rcases z with a | b
      · exact a.property
      · exact b.property
    exact (inside u).trans (inside v).symm
  · refine c.ind ?_
    rintro (u | v)
    · exact ⟨.inl ⟨u,rfl⟩⟩
    · exact ⟨.inr ⟨v,rfl⟩⟩

end WellNestedWordProblem.RelativeSurfaceMaps.BipartiteIncidence

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.BipartiteIncidence.restrict_reachable_iff
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.BipartiteIncidence.restrict_without_reachable
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.BipartiteIncidence.component_restrict_tree
