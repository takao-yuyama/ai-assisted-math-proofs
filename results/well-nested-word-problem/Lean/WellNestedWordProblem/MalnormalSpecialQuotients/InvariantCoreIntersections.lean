import WellNestedWordProblem.MalnormalSpecialQuotients.CarrierIntersectionSynchronism
import WellNestedWordProblem.MalnormalSpecialQuotients.BasedIntersectionCover
import WellNestedWordProblem.MalnormalSpecialQuotients.ConvexChainGeometry

/-! If a convex core is invariant under the deck group, gates to
the core join every component of a multiple intersection to its
part in the core. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge WellNestedWordProblem.MalnormalSpecialQuotients.CarrierAmalgam WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.Development
open scoped Pointwise
noncomputable section

variable {G L V I : Type} [Group G] {E : L→L→Prop}
variable (X : Local E V) (o : V) [MulAction G (sites X o)]

theorem quotient_intersection_components_meet_invariant_core
    (isometric : ∀ (g : G) (x y : sites X o), (metric X o).d (g • x) (g • y)=(metric X o).d x y)
    (C : Set (sites X o)) (occupied : C.Nonempty) (convexC : Convex (metric X o) C)
    (stable : ∀ g : G, ∀ x∈C, g • x∈C)
    (B : I→Set (sites X o)) (convexB : ∀ i, Convex (metric X o) (B i))
    (contact : ∀ i, (C∩B i).Nonempty) :
    let z := vertex (V := sites X o) G
    let U := ⋂ i, z '' B i
    ∀ x : U, ∃ y : U, y.val∈z '' C ∧
      ((SimpleGraph.map z (developedGraph X o)).induce U).Reachable x y := by
  classical
  let z := vertex (V := sites X o) G
  let U := ⋂ i, z '' B i
  change ∀ x : U, ∃ y : U, y.val∈z '' C ∧
    ((SimpleGraph.map z (developedGraph X o)).induce U).Reachable x y
  intro x
  let D := metric X o
  obtain ⟨p,read⟩ := (show Function.Surjective z from Quotient.mk_surjective) x.val
  have lifts (i : I) : ∃ g : G, p∈g • B i := by
    obtain ⟨b,hb,readB⟩ := Set.mem_iInter.mp x.property i
    have same : z p=z b := read.trans readB.symm
    obtain ⟨g,act⟩ := Quotient.exact same
    exact ⟨g,b,hb,act⟩
  choose g lift using lifts
  let S := ⋂ i, g i • B i
  have start : p∈S := Set.mem_iInter.mpr lift
  have cvS : Convex D S := by
    intro a ha b hb w hm
    apply Set.mem_iInter.mpr
    intro i
    exact convex_translate_of_isometric isometric (convexB i) (g i) a
      (Set.mem_iInter.mp ha i) b (Set.mem_iInter.mp hb i) w hm
  obtain ⟨q,qp⟩ := gated_of_medians (developed_has_medians X o) occupied convexC p
  have end_ : q∈S := by
    apply Set.mem_iInter.mpr
    intro i
    obtain ⟨a,inC,inB⟩ := contact i
    exact gate_preserves_convex_side (convex_translate_of_isometric isometric (convexB i) (g i))
      qp (stable (g i) a inC) (lift i) (Set.smul_mem_smul_set inB)
  have inside : z '' S⊆U := by
    rintro _ ⟨a,ha,rfl⟩
    apply Set.mem_iInter.mpr
    intro i
    obtain ⟨b,hb,rfl⟩ := Set.mem_iInter.mp ha i
    exact ⟨b,hb,(vertex_smul (g i) b).symm⟩
  let fromS : ((SimpleGraph.map z (developedGraph X o)).induce (z '' S)) →g
    ((SimpleGraph.map z (developedGraph X o)).induce U) :=
    ⟨fun v => ⟨v.val,inside v.property⟩,fun h => h⟩
  let p' : ↥(z '' S) := ⟨z p,⟨p,start,rfl⟩⟩
  let q' : ↥(z '' S) := ⟨z q,⟨q,end_,rfl⟩⟩
  have joined := projected_induced_preconnected z (convex_developed_graph_connected X o S cvS) p' q'
  have eq : fromS p'=x := Subtype.ext read
  exact ⟨fromS q',Set.mem_image_of_mem z qp.1,eq ▸ joined.map fromS⟩

theorem quotient_intersection_connected_if_core_intersection_connected
    (isometric : ∀ (g : G) (x y : sites X o), (metric X o).d (g • x) (g • y)=(metric X o).d x y)
    (C : Set (sites X o)) (occupied : C.Nonempty) (convexC : Convex (metric X o) C)
    (stable : ∀ g : G, ∀ x∈C, g • x∈C)
    (B : I→Set (sites X o)) (convexB : ∀ i, Convex (metric X o) (B i))
    (contact : ∀ i, (C∩B i).Nonempty) :
    let z := vertex (V := sites X o) G
    let U := ⋂ i, z '' B i
    ((SimpleGraph.map z (developedGraph X o)).induce (U∩z '' C)).Preconnected →
      ((SimpleGraph.map z (developedGraph X o)).induce U).Preconnected := by
  let z := vertex (V := sites X o) G
  let U := ⋂ i, z '' B i
  let Y := SimpleGraph.map z (developedGraph X o)
  change (Y.induce (U∩z '' C)).Preconnected → (Y.induce U).Preconnected
  intro base x y
  have hit v := quotient_intersection_components_meet_invariant_core X o isometric C occupied convexC
    stable B convexB contact v
  obtain ⟨a,ha,xa⟩ := hit x
  obtain ⟨b,hb,yb⟩ := hit y
  let f : (Y.induce (U∩z '' C)) →g (Y.induce U) :=
    ⟨fun p => ⟨p.val,p.property.1⟩,fun h => h⟩
  have through : (Y.induce U).Reachable a b :=
    (base ⟨a.val,⟨a.property,ha⟩⟩ ⟨b.val,⟨b.property,hb⟩⟩).map f
  exact xa.trans (through.trans yb.symm)

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.quotient_intersection_components_meet_invariant_core
