import WellNestedWordProblem.RelativeSurfaceMaps.IndexedPeripheralGraphs
import WellNestedWordProblem.RelativeSurfaceMaps.VertexBlockLinks

/-! Forming the disjoint union preserves the physical Whitehead graph
at every vertex, including the two ends of each labelled turn. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph

open WellNestedWordProblem.GraphPair WellNestedWordProblem.GraphPair.Whitehead
open WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Spanning

variable {I E K : Type} [Fintype I] [Finite K] {w : Multiword I E}
variable (H : K → PeripheralGraph w) (k : K) (u : (H k).V)

local notation "U" => indexed H
private abbrev indexedSite : (U).V := ⟨k,u⟩
local notation "x" => indexedSite H k u

theorem indexed_used : (H k).used u = (U).used x := by
  ext t
  constructor
  · intro original
    obtain ⟨s,site,phase⟩ := (H k).mem_used.mp original
    exact (U).mem_used.mpr ⟨⟨k,s⟩,(indexed_vertex H k s).trans (congrArg (Sigma.mk k) site),phase⟩
  · intro member
    obtain ⟨⟨j,s⟩,site,phase⟩ := (U).mem_used.mp member
    have there := (indexed_vertex H j s).symm.trans site
    have eq : j = k := congrArg Sigma.fst there
    subst j
    exact (H k).mem_used.mpr ⟨s,(Sigma.mk.inj_iff.mp there).2.eq,phase⟩

private def includeDart (d : (H k).Darts u) : (U).Darts x :=
  ⟨indexedDart H k d.val,by
    obtain ⟨⟨s,b⟩,site,hit⟩ := d.property
    exact ⟨(⟨k,s⟩,b),(indexed_vertex H k s).trans (congrArg (Sigma.mk k) site),
      (indexed_flag H k (s,b)).trans (congrArg (indexedDart H k) hit)⟩⟩

/-- The darts of the indexed graph at a vertex belong to that
component. The indexing neither adds nor identifies darts. -/
noncomputable def indexedDartEquiv : (H k).Darts u ≃ (U).Darts x :=
  Equiv.ofBijective (includeDart H k u) ⟨by
    intro d e eq
    apply Subtype.ext
    have edge := congrArg (fun a : (U).Darts x => a.val.1) eq
    have bit := congrArg (fun a : (U).Darts x => a.val.2) eq
    exact Prod.ext (Sigma.mk.inj_iff.mp edge).2.eq bit,
    by
      intro d
      obtain ⟨⟨⟨j,s⟩,b⟩,site,hit⟩ := d.property
      have there := (indexed_vertex H j s).symm.trans site
      have equal : j = k := congrArg Sigma.fst there
      subst j
      let e : (H k).Darts u := ⟨(H k).flagDart (s,b),⟨s,b⟩,(Sigma.mk.inj_iff.mp there).2.eq,rfl⟩
      exact ⟨e,Subtype.ext ((indexed_flag H k (s,b)).symm.trans hit)⟩⟩

/-- A local turn, with both endpoints, is unchanged by assembly. -/
noncomputable def indexedLinkEquiv :
    LocalPiece.TurnEquiv ((H k).localPiece u) ((U).localPiece x) where
  phases := indexed_used H k u
  vertices := indexedDartEquiv H k u
  flag t h b := by
    apply Subtype.ext
    let s := (H k).visitOf u t h
    let h' : t ∈ (U).used x := indexed_used H k u ▸ h
    change indexedDart H k ((H k).flagDart (s,b)) = (U).flagDart ((U).visitOf x t h',b)
    have located : (U).vertex ⟨k,s⟩ = x :=
      (indexed_vertex H k s).trans (congrArg (Sigma.mk k) ((H k).visit_site u t h))
    rw [(U).visit_eq x t h' ⟨k,s⟩ located ((H k).visit_phase u t h)]
    exact (indexed_flag H k (s,b)).symm

theorem indexed_links
    (good : ∀ k u, let L := (H k).localPiece u
      L.Uncut ∧ ∀ a b : L.V, L.component a = L.component b) :
    ∀ v : (U).V, let L := (U).localPiece v
      L.Uncut ∧ ∀ a b : L.V, L.component a = L.component b := by
  rintro ⟨k,u⟩
  let e := indexedLinkEquiv H k u
  exact ⟨e.uncut (good k u).1,e.connected (good k u).2⟩

end WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.indexedLinkEquiv
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.indexed_links
