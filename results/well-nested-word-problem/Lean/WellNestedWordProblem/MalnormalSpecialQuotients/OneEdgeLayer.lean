import WellNestedWordProblem.RelativeSurfaceMaps.ContractionStabilizers

/-! Collapse all but one geometric edge orbit of a rooted tree
action. The result has a single edge orbit, with the same edge
stabilizers and no new edge inversions. -/
namespace WellNestedWordProblem.RelativeSurfaceMaps.TreeContraction

open MullerSchupp.GroupTree MullerSchupp.GroupTreeSubdivision WellNestedWordProblem.BassSerre WNPlane.FreeFactors
attribute [local instance] WNPlane.projectInstance
noncomputable section

variable {G V : Type} [Group G] {t : Rooted V} (a : Action G V t) (chosen : Upper t)

def outsideEdgeOrbit : Set (Upper t) :=
  {x | ¬ ∃ g : G, moveEdge a g chosen=x}

theorem outside_edge_orbit_invariant : Invariant t (outsideEdgeOrbit a chosen) a := by
  intro g e ne
  rintro ⟨h,eq⟩
  apply ne
  refine ⟨g⁻¹*h,?_⟩
  change moveEdge a (MullerSchupp.GroupComparisons.GroupLaw.mul g⁻¹ h) chosen=e
  rw [moveEdge_mul,eq,←moveEdge_mul,
    show MullerSchupp.GroupComparisons.GroupLaw.mul g⁻¹ g=1 from inv_mul_cancel g]
  exact moveEdge_one a e

theorem chosen_edge_retained : chosen∉outsideEdgeOrbit a chosen :=
  fun ne => ne ⟨1,moveEdge_one a chosen⟩

abbrev edgeLayer := tree t (outsideEdgeOrbit a chosen)

abbrev edgeLayerAction := action t (outsideEdgeOrbit a chosen) a (outside_edge_orbit_invariant a chosen)

def layerRepresentative : Upper (edgeLayer a chosen) :=
  surviving t (outsideEdgeOrbit a chosen) chosen (chosen_edge_retained a chosen)

theorem surviving_edge_representative
    (f : Upper (edgeLayer a chosen)) : ∃ e : Upper t, ∃ h : e∉outsideEdgeOrbit a chosen,
    surviving t (outsideEdgeOrbit a chosen) e h=f := by
  let C := outsideEdgeOrbit a chosen
  let p := project t C
  have ed : (edgeLayer a chosen).Adj f.val ((edgeLayer a chosen).parent f.val) :=
    .inl ⟨f.property,rfl⟩
  obtain ⟨e,keep,ep⟩ := lifts t C ed
  have ends (x y : Vertex t C) (eq : p e.val=x) (eq' : p (t.parent e.val)=y) :
      Ends (edgeLayer a chosen) (surviving t C e keep) x y :=
    eq ▸ eq' ▸ surviving_ends t C keep (Or.inl ⟨rfl,rfl⟩)
  have rootEnds : Ends (edgeLayer a chosen) f f.val ((edgeLayer a chosen).parent f.val) :=
    .inl ⟨rfl,rfl⟩
  rcases ep with ⟨forward,back⟩|⟨forward,back⟩
  · exact ⟨e,keep,ends_unique _ (ends _ _ forward back) rootEnds⟩
  · exact ⟨e,keep,ends_unique _ (ends _ _ forward back).swap rootEnds⟩

theorem one_edge_orbit_in_layer (f : Upper (edgeLayer a chosen)) :
    ∃ g : G, moveEdge (edgeLayerAction a chosen) g (layerRepresentative a chosen)=f := by
  obtain ⟨e,remaining,found⟩ := surviving_edge_representative a chosen f
  have belongs : ∃ g : G, moveEdge a g chosen=e := by
    by_contra ne
    exact remaining ne
  obtain ⟨g,moves⟩ := belongs
  refine ⟨g,?_⟩
  have motion := surviving_move t (outsideEdgeOrbit a chosen) a (outside_edge_orbit_invariant a chosen)
    g chosen (chosen_edge_retained a chosen)
  change moveEdge (edgeLayerAction a chosen) g (layerRepresentative a chosen) = _ at motion
  exact motion.trans (by subst e; exact found)

theorem layer_no_inversion (no : NoInversion a) : NoInversion (edgeLayerAction a chosen) :=
  no_inversion t (outsideEdgeOrbit a chosen) a (outside_edge_orbit_invariant a chosen) no

theorem layer_edge_stabilizer {u v : Vertex t (outsideEdgeOrbit a chosen)}
    (adj : (edgeLayer a chosen).Adj u v) :
    ∃ g : G,
      Fix (edgeLayerAction a chosen) u ⊓ Fix (edgeLayerAction a chosen) v =
      Fix a (a.act g chosen.val) ⊓ Fix a (a.act g (t.parent chosen.val)) := by
  obtain ⟨e,kept,fix⟩ := edge_stabilizers t (outsideEdgeOrbit a chosen) a
    (outside_edge_orbit_invariant a chosen) adj
  have belongs : ∃ g : G, moveEdge a g chosen=e := by
    by_contra miss
    exact kept miss
  obtain ⟨g,move⟩ := belongs
  refine ⟨g,fix.trans ?_⟩
  have ends := moveEdge_spec a g chosen
  rw [move] at ends
  rcases ends with ⟨x,y⟩|⟨x,y⟩
  · rw [y,x]
  · rw [y,x]
    exact inf_comm ..

end
end WellNestedWordProblem.RelativeSurfaceMaps.TreeContraction

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.TreeContraction.one_edge_orbit_in_layer
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.TreeContraction.layer_edge_stabilizer
