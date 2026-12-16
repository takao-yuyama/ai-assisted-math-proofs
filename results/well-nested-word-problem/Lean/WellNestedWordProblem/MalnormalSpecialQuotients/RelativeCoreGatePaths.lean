import WellNestedWordProblem.MalnormalSpecialQuotients.InvariantCoreIntersections

/-! Gates give paths to a smaller convex core when every translate
meeting an intermediate carrier meets that core. This condition
also applies to the seam of two thickened carriers. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge WellNestedWordProblem.MalnormalSpecialQuotients.CarrierAmalgam WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.Development
open scoped Pointwise
noncomputable section

variable {G L V I : Type} [Group G] {E : L→L→Prop}
variable (X : Local E V) (o : V) [MulAction G (sites X o)]

theorem triple_contact_of_two_core_contacts (C A B : Set (sites X o))
    (cvC : Convex (metric X o) C) (cvB : Convex (metric X o) B)
    (meetsA : (C∩A).Nonempty) (meetsB : (A∩B).Nonempty) (meetsBC : (C∩B).Nonempty)
    (cvA : Convex (metric X o) A) : ((C∩A)∩B).Nonempty := by
  obtain ⟨x,inC,inB⟩ := meetsBC
  obtain ⟨y,yC,yA⟩ := meetsA
  obtain ⟨z,zA,zB⟩ := meetsB
  obtain ⟨p,gate⟩ := gated_of_medians (developed_has_medians X o) ⟨y,yA⟩ cvA x
  exact ⟨p,⟨gate_preserves_convex_side cvC gate yA inC yC,gate.1⟩,
    gate_preserves_convex_side cvB gate zA inB zB⟩

theorem quotient_intersection_components_meet_convex_core
    (isometric : ∀ (g : G) (x y : sites X o), (metric X o).d (g • x) (g • y)=(metric X o).d x y)
    (C U : Set (sites X o)) (inside : C⊆U) (occupied : C.Nonempty)
    (convexC : Convex (metric X o) C) (convexU : Convex (metric X o) U)
    (B : I→Set (sites X o)) (convexB : ∀ i, Convex (metric X o) (B i))
    (hit : ∀ i (g : G), (U∩g • B i).Nonempty → (C∩g • B i).Nonempty) :
    let z := vertex (V := sites X o) G
    let Q := z '' U∩⋂ i, z '' B i
    ∀ x : Q, ∃ y : Q, y.val∈z '' C ∧
      ((SimpleGraph.map z (developedGraph X o)).induce Q).Reachable x y := by
  classical
  let z := vertex (V := sites X o) G
  let Q := z '' U∩⋂ i, z '' B i
  change ∀ x : Q, ∃ y : Q, y.val∈z '' C ∧
    ((SimpleGraph.map z (developedGraph X o)).induce Q).Reachable x y
  intro x
  let D := metric X o
  obtain ⟨p,inU,read⟩ := x.property.1
  have lifts (i : I) : ∃ g : G, p∈g • B i := by
    obtain ⟨b,hb,readB⟩ := Set.mem_iInter.mp x.property.2 i
    obtain ⟨g,act⟩ := Quotient.exact (read.trans readB.symm)
    exact ⟨g,b,hb,act⟩
  choose g lift using lifts
  let S := U∩⋂ i, g i • B i
  have start : p∈S := ⟨inU,Set.mem_iInter.mpr lift⟩
  have cvTr (i : I) := convex_translate_of_isometric isometric (convexB i) (g i)
  have cvS : Convex D S := by
    intro a ha b hb w hm
    exact ⟨convexU a ha.1 b hb.1 w hm,Set.mem_iInter.mpr (fun i =>
      cvTr i a (Set.mem_iInter.mp ha.2 i) b (Set.mem_iInter.mp hb.2 i) w hm)⟩
  obtain ⟨q,qp⟩ := gated_of_medians (developed_has_medians X o) occupied convexC p
  have end_ : q∈S := by
    refine ⟨inside qp.1,Set.mem_iInter.mpr ?_⟩
    intro i
    obtain ⟨a,inC,inB⟩ := hit i (g i) ⟨p,inU,lift i⟩
    exact gate_preserves_convex_side (cvTr i) qp inC (lift i) inB
  have goesInto : z '' S⊆Q := by
    rintro _ ⟨a,ha,rfl⟩
    refine ⟨⟨a,ha.1,rfl⟩,Set.mem_iInter.mpr ?_⟩
    intro i
    obtain ⟨b,hb,rfl⟩ := Set.mem_iInter.mp ha.2 i
    exact ⟨b,hb,(vertex_smul (g i) b).symm⟩
  let fromS : ((SimpleGraph.map z (developedGraph X o)).induce (z '' S)) →g
    ((SimpleGraph.map z (developedGraph X o)).induce Q) :=
    ⟨fun v => ⟨v.val,goesInto v.property⟩,fun h => h⟩
  let p' : ↥(z '' S) := ⟨z p,⟨p,start,rfl⟩⟩
  let q' : ↥(z '' S) := ⟨z q,⟨q,end_,rfl⟩⟩
  have joined := projected_induced_preconnected z (convex_developed_graph_connected X o S cvS) p' q'
  have eq : fromS p'=x := Subtype.ext read
  exact ⟨fromS q',Set.mem_image_of_mem z qp.1,eq ▸ joined.map fromS⟩

theorem quotient_intersection_connected_via_convex_core
    (iso : ∀ (g : G) (x y : sites X o), (metric X o).d (g • x) (g • y)=(metric X o).d x y)
    (C U : Set (sites X o)) (inside : C⊆U) (occupied : C.Nonempty)
    (cvC : Convex (metric X o) C) (cvU : Convex (metric X o) U)
    (B : I→Set (sites X o)) (cvB : ∀ i, Convex (metric X o) (B i))
    (hit : ∀ i (g : G), (U∩g • B i).Nonempty → (C∩g • B i).Nonempty) :
    let z := vertex (V := sites X o) G
    let Q := ⋂ i, z '' B i
    let Y := SimpleGraph.map z (developedGraph X o)
    (Y.induce (z '' C∩Q)).Preconnected → (Y.induce (z '' U∩Q)).Preconnected := by
  let z := vertex (V := sites X o) G
  let Q := ⋂ i, z '' B i
  let Y := SimpleGraph.map z (developedGraph X o)
  change (Y.induce (z '' C∩Q)).Preconnected → (Y.induce (z '' U∩Q)).Preconnected
  intro base x y
  let f : (Y.induce (z '' C∩Q)) →g (Y.induce (z '' U∩Q)) :=
    ⟨fun p => ⟨p.val,Set.image_mono inside p.property.1,p.property.2⟩,fun h => h⟩
  have hasPath := quotient_intersection_components_meet_convex_core X o iso C U inside occupied cvC cvU
    B cvB hit
  obtain ⟨a,hA,xa⟩ := hasPath x
  obtain ⟨b,hB,yb⟩ := hasPath y
  have through : (Y.induce (z '' U∩Q)).Reachable a b :=
    (base ⟨a.val,hA,a.property.2⟩ ⟨b.val,hB,b.property.2⟩).map f
  exact xa.trans (through.trans yb.symm)

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.triple_contact_of_two_core_contacts
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.quotient_intersection_connected_via_convex_core
