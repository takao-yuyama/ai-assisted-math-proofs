import WellNestedWordProblem.RelativeSurfaceMaps.MaximumProjection
import WellNestedWordProblem.RelativeSurfaceMaps.PeripheralUnfoldFinite
import WellNestedWordProblem.RelativeSurfaceMaps.AttachmentQuotient

/-! The catalogue maximum supplies an actual marked middle graph to
which the finite unfolding applies. The unfolding introduces no
isolated vertex if the original graph had none. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph

open WellNestedWordProblem.GraphPair WellNestedWordProblem.GraphPair.Whitehead WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Spanning

variable {I E : Type} {w : Multiword I E}

private def VerticesIncident (G : PeripheralGraph w) : Prop :=
  ∀ v : G.V, ∃ d : Lit G.E', initialEnd G.src G.dst d = v

private theorem TurnPartition.verticesIncident {G : PeripheralGraph w} {a : Lit G.E'}
    (C : TurnPartition G a) (incident : VerticesIncident G) : VerticesIncident C.graph := by
  intro v
  change Option G.V at v
  rcases v with _ | v
  · exact ⟨(none,a.2),C.fold_ends.1⟩
  · by_cases atSplit : v = G.splitSite a
    · subst v
      exact ⟨(some a.1,a.2),C.fold_ends.2.1⟩
    · obtain ⟨d,at_⟩ := incident v
      refine ⟨(some d.1,d.2),?_⟩
      change initialEnd C.source C.target (some d.1,d.2) = some v
      rw [C.initialEnd_at,TurnPartition.vertexAt]
      have forgotten : TurnPartition.forgetDart a (some d.1,d.2) = d := Prod.eta _
      simp only [forgotten,at_,atSplit,false_and,ite_false]

private theorem Unfolding.verticesIncident {H G : PeripheralGraph w} {P : Projection H G}
    (chain : Unfolding P) (incident : VerticesIncident G) : VerticesIncident H := by
  induction chain with
  | refl => exact incident
  | step C _ ih => exact ih (C.verticesIncident incident)

/-- If all vertices were visited originally, they are all visited
after an unfolding in which every physical edge is still read. -/
theorem Unfolding.vertices_visited {H G : PeripheralGraph w} {P : Projection H G}
    (chain : Unfolding P) (visited : ∀ v : G.V, ∃ s, G.vertex s = v)
    (read : H.EdgesRead) (v : H.V) : ∃ s, H.vertex s = v := by
  have incident : VerticesIncident G := by
    intro v
    obtain ⟨s,here⟩ := visited v
    exact ⟨G.dart s,here⟩
  obtain ⟨⟨e,b⟩,here⟩ := chain.verticesIncident incident v
  obtain ⟨f,at_,_⟩ := (H.oriented ⟨e,read e⟩ b).property
  exact ⟨f.1,at_.trans here⟩

end WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph

namespace WellNestedWordProblem.GraphPair.Whitehead.Realization

open WellNestedWordProblem.GraphPair WellNestedWordProblem.RelativeSurfaceMaps WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph
open WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Spanning

variable {I E : Type} [Fintype I] [Fintype E] {w : Multiword I E} (M : Realization w)

private theorem middle_vertex_eq (q : (system w).Corner M.count) :
    M.middlePeripheral.vertex q = q.2.val :=
  ((system w).at_first M.gluing _).trans ((system w).middle_corner M.gluing q true)

theorem middlePeripheral_has_visit (v : M.middlePeripheral.V) :
    ∃ q : M.middlePeripheral.Visit, M.middlePeripheral.vertex q = v := by
  change Vertices M.count at v
  obtain ⟨t,ht⟩ := v.1.val.1.property.2
  let q : (system w).Corner M.count := ⟨t,⟨v,ht⟩⟩
  exact ⟨q,M.middle_vertex_eq q⟩

theorem middlePeripheral_edgesRead : M.middlePeripheral.EdgesRead := by
  change ∀ h : (system w).MiddleEdge M.count, _
  rintro ⟨e,z⟩
  let G := M.middlePeripheral
  let f : G.E' := ⟨e,z⟩
  have hit (t : Tag w) (h : t ∈ ((system w).core z.val.1).val.1) (b : Bool)
      (direction : turnGerm (cyclicNext w) (cyclicDir w) (t,b) = (e,true)) :
      ∃ s : G.Visit, (G.dart s).1 = f := by
    let q : (system w).Corner M.count := ⟨t,⟨z.val,h⟩⟩
    have origin := (G.flag_origin (q,b)).trans (M.middle_vertex_eq q)
    have labelled := (G.flag_label (q,b)).trans direction
    have flag := G.folded_dart_eq M.middlePeripheral_folded (a := G.flagDart (q,b)) (b := (f,true))
      origin labelled
    obtain ⟨s,seen⟩ := G.flag_edge (q,b)
    exact ⟨s,seen.trans (congrArg Prod.fst flag)⟩
  obtain ⟨t,⟨used,dir⟩|⟨used,dir⟩⟩ := z.property
  · exact hit t used true dir
  · change opposite (cyclicDir w t) = (e,true) at dir
    exact hit (cyclicNext w t) used false (by
      simpa only [turnGerm,Equiv.symm_apply_apply] using dir)

/-- Apply the finite unfolding to the middle graph of a catalogue
realization, retaining its defect, boundary degree and visited vertices. -/
theorem unfoldedMiddle :
    ∃ H : PeripheralGraph w, ∃ P : Projection H M.middlePeripheral,
      Unfolding P ∧ H.EdgesRead ∧ (∀ v : H.V, ∃ s, H.vertex s = v) ∧
      (∀ v, (H.localPiece v).DeletionConnected) ∧
      H.eulerDefect = M.middlePeripheral.eulerDefect ∧
      ∀ t : Tag w, Nat.card {v : H.V // t ∈ H.used v} = M.degree := by
  obtain ⟨H,P,chain,read,deletion,counts,defect⟩ :=
    M.middlePeripheral.unfold_with_phase_counts M.middlePeripheral_edgesRead
  exact ⟨H,P,chain,read,chain.vertices_visited M.middlePeripheral_has_visit read,deletion,defect,
    fun t => (counts t).trans (M.middlePeripheral_degree t)⟩

end WellNestedWordProblem.GraphPair.Whitehead.Realization

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.Unfolding.vertices_visited
#print axioms WellNestedWordProblem.GraphPair.Whitehead.Realization.unfoldedMiddle
