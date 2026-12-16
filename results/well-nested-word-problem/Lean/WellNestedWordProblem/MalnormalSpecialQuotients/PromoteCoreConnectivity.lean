import WellNestedWordProblem.MalnormalSpecialQuotients.ConnectedCarrierPair
import WellNestedWordProblem.MalnormalSpecialQuotients.ConnectedGraphPieces

/-! The connectivity step after adjoining the first carrier to
the protected core. The seam connects the two thick pieces, and
gate retraction recovers the actual based intersections. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients

theorem preconnected_union_of_preconnected {V : Type} (X : SimpleGraph V) (A B : Set V)
    (base : (A∩B).Nonempty) (liveA : (X.induce A).Preconnected) (liveB : (X.induce B).Preconnected) :
    (X.induce (A∪B)).Preconnected := by
  obtain ⟨b,hb⟩ := base
  let α : (X.induce A) →g (X.induce (A∪B)) := ⟨fun x => ⟨x.val,Or.inl x.property⟩,fun p => p⟩
  let β : (X.induce B) →g (X.induce (A∪B)) := ⟨fun x => ⟨x.val,Or.inr x.property⟩,fun p => p⟩
  have connect (x : ↥(A∪B)) : (X.induce (A∪B)).Reachable x ⟨b,Or.inl hb.1⟩ := by
    rcases x.property with h|h
    · exact (liveA ⟨x.val,h⟩ ⟨b,hb.1⟩).map α
    · exact (liveB ⟨x.val,h⟩ ⟨b,hb.2⟩).map β
  exact fun x y => (connect x).trans (connect y).symm

namespace ArtinWall

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge WellNestedWordProblem.MalnormalSpecialQuotients.CarrierAmalgam
open scoped Pointwise
noncomputable section

variable {G L V I : Type} [Group G] {E : L→L→Prop}
variable (X : Local E V) (o : V) [MulAction G (sites X o)]

theorem recover_first_carrier_intersection
    (iso : ∀ (g : G) (x y : sites X o), (metric X o).d (g • x) (g • y)=(metric X o).d x y)
    (C A U V' T B : Set (sites X o)) (base : ((C∩A)∩B).Nonempty)
    (first : C⊆U) (second : A⊆V')
    (cvC : Convex (metric X o) C) (cvA : Convex (metric X o) A)
    (cvU : Convex (metric X o) U) (cvV : Convex (metric X o) V')
    (cvB : Convex (metric X o) B)
    (safeV : ∀ (g : G), ∀ x∈V', ∀ y∈V', (metric X o).d x (g • y)≤1 → g • A=A)
    (hitC : ∀ g : G, (U∩g • B).Nonempty → (C∩g • B).Nonempty)
    (hitA : ∀ g : G, (V'∩g • B).Nonempty → (A∩g • B).Nonempty) :
    let z := vertex (V := sites X o) G
    let Y := SimpleGraph.map z (developedGraph X o)
    z '' T=z '' U∪z '' V' →
    z '' U∩z '' V'=z '' (U∩V') →
    (∀ {x y}, x∈z '' T → y∈z '' T → Y.Adj x y →
      (x∈z '' U ∧ y∈z '' U) ∨ (x∈z '' V' ∧ y∈z '' V')) →
    (Y.induce (z '' T∩z '' B)).Preconnected →
    (Y.induce (z '' (C∩A)∩z '' B)).Preconnected →
    (Y.induce (z '' A∩z '' B)).Preconnected := by
  let z := vertex (V := sites X o) G
  let Y := SimpleGraph.map z (developedGraph X o)
  dsimp only
  intro cover seam edge whole core_connected
  obtain ⟨b,⟨hC,hA⟩,hB⟩ := base
  have records (g : G) (h : ((U∩V')∩g • B).Nonempty) : ((C∩A)∩g • B).Nonempty := by
    obtain ⟨x,⟨hU,hV⟩,hB'⟩ := h
    exact triple_contact_of_two_core_contacts X o C A (g • B) cvC
      (convex_translate_of_isometric iso cvB g) ⟨b,hC,hA⟩
      (hitA g ⟨x,hV,hB'⟩) (hitC g ⟨x,hU,hB'⟩) cvA
  have seamConnected : (Y.induce ((z '' U∩z '' V')∩z '' B)).Preconnected := by
    rw [seam]
    exact carrier_pair_connection_through_core X o iso (C∩A) (U∩V') B
      (fun _ h => ⟨first h.1,second h.2⟩) ⟨b,hC,hA⟩
      (fun x hx y hy m between => ⟨cvC x hx.1 y hy.1 m between,cvA x hx.2 y hy.2 m between⟩)
      (fun x hx y hy m between => ⟨cvU x hx.1 y hy.1 m between,cvV x hx.2 y hy.2 m between⟩)
      cvB records core_connected
  have joined : (Y.induce (z '' V'∩z '' B)).Preconnected := by
    apply graph_piece_intersection_connected Y (z '' U) (z '' V') (z '' B)
    · intro x y hx hy edge_
      exact edge (cover.symm ▸ hx) (cover.symm ▸ hy) edge_
    · exact cover ▸ whole
    · exact ⟨z b,⟨⟨b,first hC,rfl⟩,b,second hA,rfl⟩,b,hB,rfl⟩
    · exact seamConnected
  exact carrier_pair_connection_retracts_to_core X o iso A V' B second ⟨b,hA⟩ cvA safeV cvB hitA joined

theorem promote_core_through_connected_amalgam
    (iso : ∀ (g : G) (x y : sites X o), (metric X o).d (g • x) (g • y)=(metric X o).d x y)
    (C A U V' T : Set (sites X o)) (B : I→Set (sites X o))
    (b : sites X o) (bC : b∈C) (bA : b∈A) (bB : ∀ i, b∈B i)
    (first : C⊆U) (second : A⊆V')
    (cvC : Convex (metric X o) C) (cvA : Convex (metric X o) A)
    (cvU : Convex (metric X o) U) (cvV : Convex (metric X o) V')
    (cvB : ∀ i, Convex (metric X o) (B i))
    (hitC : ∀ i (g : G), (U∩g • B i).Nonempty → (C∩g • B i).Nonempty)
    (hitA : ∀ i (g : G), (V'∩g • B i).Nonempty → (A∩g • B i).Nonempty) :
    let z := vertex (V := sites X o) G
    let Y := SimpleGraph.map z (developedGraph X o)
    z '' T=z '' U∪z '' V' →
    (∀ i, z '' A∩z '' B i=z '' (A∩B i)) →
    (∀ J : Set I, (Y.induce (⋂ j : J, z '' (A∩B j.val))).Preconnected) →
    (∀ J : Set I, (Y.induce (z '' C∩⋂ j : J, z '' B j.val)).Preconnected) →
    ∀ J : Set I, (Y.induce (z '' T∩⋂ j : J, z '' B j.val)).Preconnected := by
  let z := vertex (V := sites X o) G
  let Y := SimpleGraph.map z (developedGraph X o)
  dsimp only
  intro cover exactPairs familyA familyC J
  let Q := ⋂ j : J, z '' B j.val
  have connectionA : (Y.induce (z '' A∩Q)).Preconnected := by
    by_cases filled : J.Nonempty
    · obtain ⟨i,hi⟩ := filled
      have equality : (⋂ j : J, z '' (A∩B j.val))=z '' A∩Q := by
        ext v
        constructor
        · intro found
          have reads (j : J) : v∈z '' A∩z '' B j.val :=
            (exactPairs j.val).symm ▸ Set.mem_iInter.mp found j
          exact ⟨(reads ⟨i,hi⟩).1,Set.mem_iInter.mpr (fun j => (reads j).2)⟩
        · intro found
          exact Set.mem_iInter.mpr (fun j =>
            exactPairs j.val ▸ ⟨found.1,Set.mem_iInter.mp found.2 j⟩)
      exact equality ▸ familyA J
    · have empty : Q=Set.univ := by
        apply Set.eq_univ_of_forall
        intro v
        exact Set.mem_iInter.mpr (fun j => (filled ⟨j.val,j.property⟩).elim)
      rw [empty,Set.inter_univ]
      exact projected_induced_preconnected z (convex_developed_graph_connected X o A cvA)
  have cU := quotient_intersection_connected_via_convex_core X o iso C U first ⟨b,bC⟩ cvC cvU
    (fun j : J => B j.val) (fun j => cvB j.val) (fun j => hitC j.val) (familyC J)
  have cV := quotient_intersection_connected_via_convex_core X o iso A V' second ⟨b,bA⟩ cvA cvV
    (fun j : J => B j.val) (fun j => cvB j.val) (fun j => hitA j.val) connectionA
  have base : ((z '' U∩Q)∩(z '' V'∩Q)).Nonempty := by
    have inQ : z b∈Q := Set.mem_iInter.mpr (fun j => ⟨b,bB j.val,rfl⟩)
    exact ⟨z b,⟨⟨b,first bC,rfl⟩,inQ⟩,⟨b,second bA,rfl⟩,inQ⟩
  change (Y.induce (z '' T∩Q)).Preconnected
  rw [cover,Set.union_inter_distrib_right]
  exact preconnected_union_of_preconnected Y (z '' U∩Q) (z '' V'∩Q) base cU cV

end
end ArtinWall
end WellNestedWordProblem.MalnormalSpecialQuotients

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.recover_first_carrier_intersection
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.promote_core_through_connected_amalgam
