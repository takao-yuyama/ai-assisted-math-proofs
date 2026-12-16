import WellNestedWordProblem.RelativeSurfaceMaps.BipartiteComponentMaps

/-! Disjoint sums and changes of coordinates for incidence diagrams. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.BipartiteIncidence

open SimpleGraph
open scoped BigOperators

variable {U : Type} {L R D : U → Type} (B : ∀ u, BipartiteIncidence (L u) (R u) (D u))

def blockSum : BipartiteIncidence (Σ u, L u) (Σ u, R u) (Σ u, D u) where
  left d := ⟨d.1,(B d.1).left d.2⟩
  right d := ⟨d.1,(B d.1).right d.2⟩

def includeBlock (u : U) : Map (B u) (blockSum B) where
  left := Sigma.mk u
  right := Sigma.mk u
  edge := Sigma.mk u
  left_edge _ := rfl
  right_edge _ := rfl

def includeWithout (u : U) (e : D u) :
    Map ((B u).without e) ((blockSum B).without ⟨u,e⟩) where
  left := Sigma.mk u
  right := Sigma.mk u
  edge d := ⟨⟨u,d.val⟩,fun h => d.property (Sigma.mk.inj_iff.mp h).2.eq⟩
  left_edge _ := rfl
  right_edge _ := rfl

/-- Every component of the disjoint sum belongs to a unique block. -/
def blockComponents : (blockSum B).Component ≃ Σ u, (B u).Component where
  toFun := (blockSum B).descend
    (fun l => ⟨l.1,(B l.1).leftComponent l.2⟩)
    (fun r => ⟨r.1,(B r.1).rightComponent r.2⟩)
    (fun d => congrArg (Sigma.mk d.1) ((B d.1).edge_component d.2))
  invFun c := (includeBlock B c.1).componentMap c.2
  left_inv c := by
    refine c.ind ?_
    rintro (⟨u,l⟩ | ⟨u,r⟩) <;> rfl
  right_inv := by
    rintro ⟨u,c⟩
    refine c.ind ?_
    rintro (l | r) <;> rfl

/-- A disjoint union of incidence forests is a forest with named edges. -/
theorem blockSum_forest [Finite U] [∀ u, Finite (L u)] [∀ u, Finite (R u)] [∀ u, Finite (D u)]
    (forest : ∀ u, (B u).IsForest) : (blockSum B).IsForest := by
  let := Fintype.ofFinite U
  apply (blockSum B).isForest_of_card_components_add_edges
  simp only [Nat.card_congr (blockComponents B),Nat.card_sigma,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun u _ => (B u).card_components_add_edges (forest u))

namespace Map

variable {L₁ R₁ D₁ L₂ R₂ D₂ : Type}
variable {A : BipartiteIncidence L₁ R₁ D₁} {C : BipartiteIncidence L₂ R₂ D₂} (f : Map A C)

theorem reflect_forest (left : Function.Injective f.left) (right : Function.Injective f.right)
    (edges : Function.Injective f.edge) (forest : C.IsForest) : A.IsForest := by
  refine ⟨forest.acyclic.comap f.hom ?_,?_⟩
  · rintro (l | r) (l' | r') same
    · exact congrArg Sum.inl (left (Sum.inl.inj same))
    · exact (Sum.inl_ne_inr same).elim
    · exact (Sum.inr_ne_inl same).elim
    · exact congrArg Sum.inr (right (Sum.inr.inj same))
  · intro d e same
    apply edges
    apply forest.uniqueEdge
    exact Prod.ext ((f.left_edge d).symm.trans
      ((congrArg (f.left ∘ Prod.fst) same).trans (f.left_edge e)))
      ((f.right_edge d).symm.trans ((congrArg (f.right ∘ Prod.snd) same).trans (f.right_edge e)))

noncomputable def reindexComponents (left : Function.Bijective f.left)
    (right : Function.Bijective f.right) (edge : Function.Surjective f.edge) : A.Component ≃ C.Component :=
  Equiv.ofBijective f.componentMap
    (f.componentMap_bijective left.2 right.2 edge
      (fun eq => congrArg A.leftComponent (left.1 eq))
      (fun eq => congrArg A.rightComponent (right.1 eq)))

def without (edges : Function.Injective f.edge) (e : D₁) : Map (A.without e) (C.without (f.edge e)) where
  left := f.left
  right := f.right
  edge d := ⟨f.edge d.val,fun h => d.property (edges h)⟩
  left_edge d := f.left_edge d.val
  right_edge d := f.right_edge d.val

theorem without_edge_surjective (inj : Function.Injective f.edge) (surj : Function.Surjective f.edge)
    (e : D₁) : Function.Surjective (f.without inj e).edge := by
  intro q
  obtain ⟨d,hit⟩ := surj q.val
  have different : d ≠ e := fun h => q.property (hit.symm.trans (congrArg f.edge h))
  exact ⟨⟨d,different⟩,Subtype.ext hit⟩

/-- With bijective coordinates, reachability can be read in either diagram
after removing the corresponding physical edges. -/
theorem reflect_without_reachable (left : Function.Injective f.left)
    (right : Function.Injective f.right) (edge : Function.Bijective f.edge) (e : D₁)
    {u v : L₁ ⊕ R₁}
    (path : (C.without (f.edge e)).graph.Reachable (f.node u) (f.node v)) :
    (A.without e).graph.Reachable u v :=
  (f.without edge.1 e).reachable_of_map (f.without_edge_surjective edge.1 edge.2 e)
    (fun h => congrArg (A.without e).leftComponent (left h))
    (fun h => congrArg (A.without e).rightComponent (right h)) path

end Map
end WellNestedWordProblem.RelativeSurfaceMaps.BipartiteIncidence

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.BipartiteIncidence.blockSum_forest
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.BipartiteIncidence.Map.reflect_forest
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.BipartiteIncidence.Map.reflect_without_reachable
