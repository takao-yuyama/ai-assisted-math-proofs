import WellNestedWordProblem.RelativeSurfaceMaps.ComponentTrees
import WellNestedWordProblem.RelativeSurfaceMaps.MatchedIncidences

/-! Edge orbits in a component of the retained forest are actual Bass--Serre
edge classes. The orientation on retained lifts determines their two ends. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies.Placement

open Function MullerSchupp.GroupTree WellNestedWordProblem.BassSerre WellNestedWordProblem.GraphPair.Whitehead.BoundaryCut
attribute [local instance] WNPlane.projectInstance

noncomputable section

variable {G V : Type} [Group G] {t : Rooted V} {a : Action G V t}
variable {d : Domain a} {M : PartialMatching d} (B : Placement M)

def edgeSource (e : B.Edges) : B.Vertices :=
  ⟨(e.val.1, e.val.2.1), (B.retained_edge_ends e).1⟩

def edgeTarget (e : B.Edges) : B.Vertices :=
  ⟨(e.val.1, e.val.2.2), (B.retained_edge_ends e).2⟩

theorem edge_adj (e : B.Edges) : B.forest.Adj (B.edgeSource e) (B.edgeTarget e) :=
  ⟨rfl, Or.inl e.property⟩

theorem edge_source_move (g : G) (e : B.Edges) :
    letI := B.edgeAction
    letI := B.vertexAction
    B.edgeSource (g • e) = g • B.edgeSource e :=
  Subtype.ext rfl

theorem edge_target_move (g : G) (e : B.Edges) :
    letI := B.edgeAction
    letI := B.vertexAction
    B.edgeTarget (g • e) = g • B.edgeTarget e :=
  Subtype.ext rfl

theorem edge_endpoints {v w : B.Vertices} (h : B.forest.Adj v w) :
    ∃ e : B.Edges, (B.edgeSource e = v ∧ B.edgeTarget e = w) ∨
      (B.edgeSource e = w ∧ B.edgeTarget e = v) := by
  obtain ⟨sameSheet, forward | backward⟩ := h
  · let e : B.Edges := ⟨(v.val.1, v.val.2, w.val.2), forward⟩
    exact ⟨e, Or.inl ⟨Subtype.ext rfl, Subtype.ext (Prod.ext sameSheet rfl)⟩⟩
  · let e : B.Edges := ⟨(v.val.1, w.val.2, v.val.2), backward⟩
    exact ⟨e, Or.inr ⟨Subtype.ext (Prod.ext sameSheet rfl), Subtype.ext rfl⟩⟩

theorem edge_eq_of_ends {e f : B.Edges} (l : B.edgeSource e = B.edgeSource f)
    (r : B.edgeTarget e = B.edgeTarget f) : e = f :=
  Subtype.ext (Prod.ext
    (congrArg (fun v : B.Vertices => v.val.1) l)
    (Prod.ext (congrArg (fun v : B.Vertices => v.val.2) l)
      (congrArg (fun v : B.Vertices => v.val.2) r)))

theorem edge_not_reverse (no : NoInversion a) {e f : B.Edges}
    (l : B.edgeSource e = B.edgeTarget f) (r : B.edgeTarget e = B.edgeSource f) : False := by
  letI := vertexMulAction a
  letI := B.sheetAction
  have sheet := congrArg (fun v : B.Vertices => v.val.1) l
  have first := congrArg (fun v : B.Vertices => v.val.2) r
  have last := congrArg (fun v : B.Vertices => v.val.2) l
  change e.val.1 = f.val.1 at sheet
  change e.val.2.2 = f.val.2.1 at first
  change e.val.2.1 = f.val.2.2 at last
  let left (q : EdgeClass a) := (representative d q).src
  let right (q : EdgeClass a) := (representative d q).dst
  apply retained_edge_reverse_impossible left right B.allowed (representatives_no_reverse d no) e.property
  change edgeLifts (G := G) left right B.allowed e.val.1 e.val.2.2 e.val.2.1
  rw [sheet, first, last]
  exact f.property

def edgeComponent (e : B.Edges) : B.Components :=
  B.forest.connectedComponentMk (B.edgeSource e)

theorem edge_target_component (e : B.Edges) :
    B.forest.connectedComponentMk (B.edgeTarget e) = B.edgeComponent e :=
  SimpleGraph.ConnectedComponent.sound (B.edge_adj e).symm.reachable

theorem edge_component_move (g : G) (e : B.Edges) :
    letI := B.edgeAction
    letI := B.componentAction
    B.edgeComponent (g • e) = g • B.edgeComponent e := by
  let _ := B.edgeAction
  let _ := B.vertexAction
  let _ := B.componentAction
  unfold edgeComponent
  rw [B.edge_source_move]
  exact B.component_mk_move g _

variable (c : B.Components)

abbrev ComponentEdge := Fiber B.edgeComponent c

@[instance_reducible] def componentEdgeAction : MulAction (B.ComponentGroup c) (B.ComponentEdge c) :=
  letI := B.edgeAction
  letI := B.componentAction
  fiberAction B.edgeComponent B.edge_component_move c

def componentEdgeSource (e : B.ComponentEdge c) : c :=
  ⟨B.edgeSource e.val, e.property⟩

def componentEdgeTarget (e : B.ComponentEdge c) : c :=
  ⟨B.edgeTarget e.val, (B.edge_target_component e.val).trans e.property⟩

def rootedEdge (e : B.ComponentEdge c) : Edge (B.componentTree c) :=
  ⟨B.componentEdgeSource c e, B.componentEdgeTarget c e,
    (B.component_adj c _ _).mpr (B.edge_adj e.val)⟩

theorem rooted_edge_move (g : B.ComponentGroup c) (e : B.ComponentEdge c) :
    letI := B.componentEdgeAction c
    B.rootedEdge c (g • e) = (B.componentTreeAction c).onEdge g (B.rootedEdge c e) :=
  Edge.ext (Subtype.ext rfl) (Subtype.ext rfl)

theorem rooted_edge_representative (e : Edge (B.componentTree c)) :
    ∃ f : B.ComponentEdge c, B.rootedEdge c f = e ∨ (B.rootedEdge c f).rev = e := by
  have h : B.forest.Adj e.src.val e.dst.val := (B.component_adj c _ _).mp e.edge
  obtain ⟨f, ⟨l, r⟩ | ⟨l, r⟩⟩ := B.edge_endpoints h
  · let copy : B.ComponentEdge c :=
      ⟨f, (congrArg B.forest.connectedComponentMk l).trans e.src.property⟩
    exact ⟨copy, Or.inl (Edge.ext (Subtype.ext l) (Subtype.ext r))⟩
  · let copy : B.ComponentEdge c :=
      ⟨f, (congrArg B.forest.connectedComponentMk l).trans e.dst.property⟩
    exact ⟨copy, Or.inr (Edge.ext (Subtype.ext r) (Subtype.ext l))⟩

set_option maxHeartbeats 1300000 in
/-- Quotient by the component stabilizer and forget the selected
orientation to obtain the usual Bass--Serre edge classes. -/
def componentLocalEdgeOrbits (no : NoInversion a) :
    letI := B.componentEdgeAction c
    MulAction.orbitRel.Quotient (B.ComponentGroup c) (B.ComponentEdge c) ≃ EdgeClass (B.componentTreeAction c) := by
  let _ := B.componentEdgeAction c
  let read : MulAction.orbitRel.Quotient (B.ComponentGroup c) (B.ComponentEdge c) →
      EdgeClass (B.componentTreeAction c) :=
    Quotient.map (B.rootedEdge c) (by
      intro x y rel
      obtain ⟨g, move⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp rel)
      exact ⟨g⁻¹, Or.inl (by rw [← B.rooted_edge_move, ← move, inv_smul_smul])⟩)
  apply Equiv.ofBijective read
  constructor
  · intro x y
    induction x using Quotient.inductionOn with
    | _ e =>
      induction y using Quotient.inductionOn with
      | _ f =>
        intro equal
        have eq : orbitEdge (B.componentTreeAction c) (B.rootedEdge c e) =
            orbitEdge (B.componentTreeAction c) (B.rootedEdge c f) := equal
        obtain ⟨g, direct | backward⟩ := Quotient.exact eq
        · rw [← B.rooted_edge_move] at direct
          have l := congrArg (fun ed : Edge (B.componentTree c) => ed.src.val) direct
          have r := congrArg (fun ed : Edge (B.componentTree c) => ed.dst.val) direct
          have hit : g • e = f := Subtype.ext (B.edge_eq_of_ends l r)
          exact (Quotient.sound (MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr ⟨g, hit⟩))).symm
        · rw [← B.rooted_edge_move] at backward
          have l := congrArg (fun ed : Edge (B.componentTree c) => ed.src.val) backward
          have r := congrArg (fun ed : Edge (B.componentTree c) => ed.dst.val) backward
          exact (B.edge_not_reverse no r l).elim
  · intro q
    obtain ⟨e, rfl⟩ := Quotient.exists_rep q
    obtain ⟨f, rfl | eq⟩ := B.rooted_edge_representative c e
    · exact ⟨⟦f⟧, rfl⟩
    · refine ⟨⟦f⟧, ?_⟩
      change orbitEdge (B.componentTreeAction c) (B.rootedEdge c f) = orbitEdge _ e
      rw [← eq, orbitEdge_rev]

/-- Summing the component edge classes recovers precisely the edge
copies of the partial matching. -/
def componentEdgeOrbits (no : NoInversion a) :
    (Σ q : B.ComponentOrbit, EdgeClass (B.componentTreeAction q.out)) ≃ (Σ j, M.EdgeCopy j) := by
  letI := B.edgeAction
  letI := B.componentAction
  let localOrbits := Equiv.sigmaCongrRight
    (fun q : B.ComponentOrbit => (B.componentLocalEdgeOrbits q.out no).symm)
  exact localOrbits.trans ((orbitFibers B.edgeComponent B.edge_component_move).trans B.edgeOrbits.symm)

theorem finite_component_edges [Finite (EdgeClass a)] (no : NoInversion a) :
    Finite (EdgeClass (B.componentTreeAction c)) := by
  letI := B.edgeAction
  letI := B.componentAction
  letI := B.componentEdgeAction c
  let _ (q : EdgeClass a) : Finite (M.EdgeCopy q) :=
    Finite.of_injective (B.edgeSheet q) (B.edgeSheet_injective q)
  let _ : Finite (MulAction.orbitRel.Quotient G B.Edges) :=
    Finite.of_injective B.edgeOrbits.symm B.edgeOrbits.symm.injective
  obtain ⟨f⟩ := fiber_orbits_inject B.edgeComponent B.edge_component_move c
  exact Finite.of_injective (f ∘ (B.componentLocalEdgeOrbits c no).symm)
    (f.injective.comp (B.componentLocalEdgeOrbits c no).symm.injective)

end

end WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies.Placement

namespace WellNestedWordProblem.BassSerre

open MullerSchupp.GroupTree MullerSchupp.GroupTreeSubdivision
attribute [local instance] WNPlane.projectInstance

/-- A finite set of unoriented edge classes supplies a finite list of
representatives in the parent-relation model of a tree. -/
theorem finite_edge_orbits_of_classes {G V : Type} [Group G] {t : Rooted V}
    (a : Action G V t) [Finite (EdgeClass a)] : FiniteEdgeOrbits a := by
  classical
  let _ := Fintype.ofFinite (EdgeClass a)
  have existsUpper (q : EdgeClass a) : ∃ u : Upper t, orbitEdge a (downward u) = q := by
    obtain ⟨u, ends⟩ := endpoints t q.out.edge
    exact ⟨u, (orbit_ends ends).trans q.out_eq⟩
  choose u picks using existsUpper
  refine ⟨(Finset.univ.toList : List (EdgeClass a)).map u, ?_⟩
  intro v
  let q := orbitEdge a (downward v)
  refine ⟨u q, List.mem_map.mpr ⟨q, Finset.mem_toList.mpr (Finset.mem_univ q), rfl⟩, ?_⟩
  have same : orbitEdge a (downward (u q)) = orbitEdge a (downward v) := picks q
  obtain ⟨g, direct | backwards⟩ := Quotient.exact same
  · have ends : Ends t v (a.act g (u q).val) (a.act g (t.parent (u q).val)) :=
      Or.inl ⟨(congrArg Edge.src direct).symm, (congrArg Edge.dst direct).symm⟩
    exact ⟨g, ends_unique t (moveEdge_spec a g (u q)) ends⟩
  · have ends : Ends t v (a.act g (u q).val) (a.act g (t.parent (u q).val)) :=
      Or.inr ⟨(congrArg Edge.src backwards).symm, (congrArg Edge.dst backwards).symm⟩
    exact ⟨g, ends_unique t (moveEdge_spec a g (u q)) ends⟩

end WellNestedWordProblem.BassSerre

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies.Placement.rooted_edge_representative
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies.Placement.componentLocalEdgeOrbits
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies.Placement.componentEdgeOrbits
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies.Placement.finite_component_edges

#print axioms WellNestedWordProblem.BassSerre.finite_edge_orbits_of_classes
