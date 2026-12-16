import WellNestedWordProblem.RelativeSurfaceMaps.PeripheralConnectedPart
import WellNestedWordProblem.RelativeSurfaceMaps.PeripheralUnfoldCut
import WellNestedWordProblem.RelativeSurfaceMaps.VertexBlockLinks

/-! An edge-closed region preserves the whole Whitehead link at
every retained vertex, with all copies of each turn. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph

open WellNestedWordProblem.GraphPair WellNestedWordProblem.GraphPair.Whitehead WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Spanning

variable {I E : Type} {w : Multiword I E} (G : PeripheralGraph w)
variable (S : Set G.V) (closed : G.EdgeClosed S)

local notation "H" => G.restrict S closed

private def forgetDart (d : Lit (H).E') : Lit G.E' := (d.1.val,d.2)

theorem restrict_flag (f : Flag (H).Visit) :
    forgetDart G S closed ((H).flagDart f) = G.flagDart (f.1.val,f.2) := by
  rcases f with ⟨s,b⟩
  cases b <;> rfl

theorem restrict_edgesRead (read : G.EdgesRead) : (H).EdgesRead := by
  intro e
  obtain ⟨s,hit⟩ := read e.val
  have included : G.vertex s ∈ S := by
    change initialEnd G.src G.dst (G.dart s) ∈ S
    rcases hs : G.dart s with ⟨a,b⟩
    rw [hs] at hit
    change a = e.val at hit
    subst a
    cases b
    · exact (closed e.val).mp e.property
    · exact e.property
  exact ⟨⟨s,included⟩,Subtype.ext hit⟩

theorem restrict_vertices_visited (visited : ∀ v, ∃ s, G.vertex s = v) (u : (H).V) :
    ∃ s, (H).vertex s = u := by
  obtain ⟨s,at_⟩ := visited u.val
  let h : G.vertex s ∈ S := at_.symm ▸ u.property
  exact ⟨⟨s,h⟩,Subtype.ext ((G.restrict_vertex S closed ⟨s,h⟩).trans at_)⟩

variable [Fintype I] (u : S)

theorem restrict_used : (H).used u = G.used u.val := by
  ext t
  constructor
  · intro h
    obtain ⟨s,site,phase⟩ := (H).mem_used.mp h
    exact G.mem_used.mpr ⟨s.val,(G.restrict_vertex S closed s).symm.trans (congrArg Subtype.val site),phase⟩
  · intro h
    obtain ⟨s,site,phase⟩ := G.mem_used.mp h
    let at_ : G.vertex s ∈ S := site.symm ▸ u.property
    exact (H).mem_used.mpr ⟨⟨s,at_⟩,Subtype.ext ((G.restrict_vertex S closed _).trans site),phase⟩

private def restrictDartMap (d : (H).Darts u) : G.Darts u.val :=
  ⟨forgetDart G S closed d.val,by
    obtain ⟨⟨s,b⟩,site,hit⟩ := d.property
    exact ⟨(s.val,b),(G.restrict_vertex S closed s).symm.trans (congrArg Subtype.val site),
      (G.restrict_flag S closed (s,b)).symm.trans (congrArg (forgetDart G S closed) hit)⟩⟩

noncomputable def restrictDartEquiv : (H).Darts u ≃ G.Darts u.val :=
  Equiv.ofBijective (G.restrictDartMap S closed u) ⟨by
    intro a b eq
    exact Subtype.ext (Prod.ext (Subtype.ext (congrArg (fun d : G.Darts u.val => d.val.1) eq))
      (congrArg (fun d : G.Darts u.val => d.val.2) eq)),
    by
      intro d
      obtain ⟨⟨s,b⟩,site,hit⟩ := d.property
      let at_ : G.vertex s ∈ S := site.symm ▸ u.property
      let r : (H).Visit := ⟨s,at_⟩
      let pre : (H).Darts u := ⟨(H).flagDart (r,b),⟨r,b⟩,
        Subtype.ext ((G.restrict_vertex S closed r).trans site),rfl⟩
      exact ⟨pre,Subtype.ext ((G.restrict_flag S closed (r,b)).trans hit)⟩⟩

/-- Restricting to a union of components leaves the vertex links
unchanged as marked turn graphs. -/
noncomputable def restrictLinkEquiv : LocalPiece.TurnEquiv ((H).localPiece u) (G.localPiece u.val) where
  phases := G.restrict_used S closed u
  vertices := G.restrictDartEquiv S closed u
  flag t h b := by
    apply Subtype.ext
    let r := (H).visitOf u t h
    let h' : t ∈ G.used u.val := (G.restrict_used S closed u) ▸ h
    change forgetDart G S closed ((H).flagDart (r,b)) = G.flagDart (G.visitOf u.val t h',b)
    have place : G.vertex r.val = u.val :=
      (G.restrict_vertex S closed r).symm.trans (congrArg Subtype.val ((H).visit_site u t h))
    rw [G.visit_eq u.val t h' r.val place ((H).visit_phase u t h)]
    exact G.restrict_flag S closed (r,b)

end WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.restrict_edgesRead
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.restrictLinkEquiv
