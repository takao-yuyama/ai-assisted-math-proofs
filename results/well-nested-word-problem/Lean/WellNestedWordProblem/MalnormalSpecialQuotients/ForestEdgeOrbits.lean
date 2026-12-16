import WellNestedWordProblem.MalnormalSpecialQuotients.EdgeOrbitCount

/-! A component of an invariant forest inherits the original edge groups.
If some edge is missing from the forest, its orbit cannot appear in the
component. This gives a strictly smaller complexity for induction. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling

open WellNestedWordProblem.GraphPair.Whitehead.BoundaryCut
open WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies
open WNPlane.TreeAction (Preserves)
noncomputable section

variable {G V : Type} [Group G] [MulAction G V] {X F : SimpleGraph V}
variable (moves : Preserves G F) (c : F.ConnectedComponent)

abbrev PartGroup := letI := partAction F moves; MulAction.stabilizer G c

@[instance_reducible] def forestComponentAction : MulAction (PartGroup moves c) c :=
  letI := partAction F moves
  fiberAction F.connectedComponentMk (vertex_moves F moves) c

theorem forest_component_moves :
    letI := forestComponentAction moves c
    Preserves (PartGroup moves c) c.toSimpleGraph := fun g _ _ ed => moves g.val ed

theorem forest_component_full_stabilizer (x : c) :
    letI := forestComponentAction moves c
    (MulAction.stabilizer (PartGroup moves c) x).map (PartGroup moves c).subtype =
      MulAction.stabilizer G x.val := by
  let _ := partAction F moves
  let _ := forestComponentAction moves c
  ext g
  constructor
  · rintro ⟨h,eq,rfl⟩
    exact congrArg Subtype.val (show h • x=x from eq)
  · intro fix
    have hx : F.connectedComponentMk x.val=c := x.property
    have hc : g • c=c := by
      rw [←hx,←vertex_moves]
      exact congrArg F.connectedComponentMk fix
    exact ⟨⟨g,hc⟩,Subtype.ext fix,rfl⟩

theorem forest_component_full_edge_stabilizer (x y : c) :
    letI := forestComponentAction moves c
    ((MulAction.stabilizer (PartGroup moves c) x) ⊓ (MulAction.stabilizer (PartGroup moves c) y)).map
      (PartGroup moves c).subtype = MulAction.stabilizer G x.val ⊓ MulAction.stabilizer G y.val := by
  let _ := forestComponentAction moves c
  let K := PartGroup moves c
  ext g
  constructor
  · rintro ⟨h,hxy,rfl⟩
    exact ⟨(congrArg Subtype.val (show h • x=x from hxy.1)),
      (congrArg Subtype.val (show h • y=y from hxy.2))⟩
  · intro h
    obtain ⟨a,ax,ha⟩ := (SetLike.ext_iff.mp (forest_component_full_stabilizer moves c x) g).mpr h.1
    obtain ⟨b,by_,hb⟩ := (SetLike.ext_iff.mp (forest_component_full_stabilizer moves c y) g).mpr h.2
    have same : a=b := K.subtype_injective (ha.trans hb.symm)
    exact ⟨a,⟨ax,same.symm ▸ by_⟩,ha⟩

private def forgetComponentEdge (le : F≤X) (e : DirectedEdge c.toSimpleGraph) :
    DirectedEdge X := ⟨(e.val.1.val,e.val.2.val),le e.property⟩

def forestComponentOrbitEmbedding (le : F≤X) (bigMoves : Preserves G X) :
    letI := forestComponentAction moves c
    DirectedOrbit (forest_component_moves moves c) ↪ DirectedOrbit bigMoves := by
  let _ := partAction F moves
  let _ := forestComponentAction moves c
  let _ := directedAction (forest_component_moves moves c)
  let _ := directedAction bigMoves
  let z := forgetComponentEdge c le
  let q := Quotient.map z (sa := MulAction.orbitRel (PartGroup moves c) (DirectedEdge c.toSimpleGraph))
    (sb := MulAction.orbitRel G (DirectedEdge X)) (by
      intro x y rel
      obtain ⟨g,hg⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp rel)
      exact MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr ⟨g.val,congrArg z hg⟩))
  refine ⟨q,?_⟩
  intro i j
  induction i using Quotient.inductionOn with
  | _ a =>
    induction j using Quotient.inductionOn with
    | _ b =>
      intro eq
      have same : (⟦z a⟧ : DirectedOrbit bigMoves)=⟦z b⟧ := eq
      obtain ⟨g,hg⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp (Quotient.exact same))
      have first : g • b.val.1.val=a.val.1.val := congrArg (fun e => e.val.1) hg
      have last : g • b.val.2.val=a.val.2.val := congrArg (fun e => e.val.2) hg
      have fixed : g • c=c :=
        (congrArg (g • ·) b.val.1.property).symm.trans
          ((vertex_moves F moves g b.val.1.val).symm.trans
            ((congrArg F.connectedComponentMk first).trans a.val.1.property))
      exact Quotient.sound (MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr
        ⟨⟨g,fixed⟩,Subtype.ext (Prod.ext (Subtype.ext first) (Subtype.ext last))⟩))

theorem forest_component_orbits_strict (le : F≤X) (bigMoves : Preserves G X)
    (compact : Cocompact (A := G) X) {u v : V} (e : X.Adj u v) (missing : ¬ F.Adj u v) :
    letI := forestComponentAction moves c
    Cocompact (A := PartGroup moves c) c.toSimpleGraph ∧
      Nat.card (DirectedOrbit (forest_component_moves moves c)) < Nat.card (DirectedOrbit bigMoves) := by
  let _ := partAction F moves
  let _ := forestComponentAction moves c
  obtain ⟨fv,fe⟩ := finite_orbits_of_cocompact bigMoves compact
  let f := forestComponentOrbitEmbedding moves c le bigMoves
  obtain ⟨i⟩ := fiber_orbits_inject F.connectedComponentMk (vertex_moves F moves) c
  let _ : Finite (MulAction.orbitRel.Quotient (PartGroup moves c) c) :=
    Finite.of_injective i i.injective
  let _ : Finite (DirectedOrbit (forest_component_moves moves c)) :=
    Finite.of_injective f f.injective
  refine ⟨cocompact_of_finite_orbits (forest_component_moves moves c) inferInstance inferInstance,?_⟩
  have gap : ¬ Function.Surjective f := by
    intro onto
    obtain ⟨q,hq⟩ := onto (⟦⟨(u,v),e⟩⟧ : DirectedOrbit bigMoves)
    let _ := directedAction bigMoves
    induction q using Quotient.inductionOn with
    | _ a =>
      have same : (⟦⟨(u,v),e⟩⟧ : DirectedOrbit bigMoves)=
          ⟦forgetComponentEdge c le a⟧ := hq.symm
      obtain ⟨g,hg⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp (Quotient.exact same))
      have first : g • a.val.1.val=u := congrArg (fun x => x.val.1) hg
      have last : g • a.val.2.val=v := congrArg (fun x => x.val.2) hg
      exact missing (first ▸ last ▸ moves g a.property)
  let _ : Fintype (DirectedOrbit (forest_component_moves moves c)) := Fintype.ofFinite _
  let _ : Fintype (DirectedOrbit bigMoves) := Fintype.ofFinite _
  simpa only [Nat.card_eq_fintype_card] using Fintype.card_lt_of_injective_not_surjective f f.injective gap

end
end WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling.forest_component_full_edge_stabilizer
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling.forest_component_orbits_strict
