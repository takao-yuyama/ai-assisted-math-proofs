import WellNestedWordProblem.MalnormalSpecialQuotients.BoundedTreeAction
import WellNestedWordProblem.CubicalGeometry.PhysicalWallMultiplicity

/-! Every edge of the tree path is detected by the corresponding
transverse wall in a tree of wallspaces. This bounds tree distance
by the number of indexed separating walls. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

open SimpleGraph
open WellNestedWordProblem.Geometry.Walls
noncomputable section

variable {T V W : Type} {X : SimpleGraph T}

def transverseSign (d : X.Dart) (t : T) : Bool := by
  classical
  exact decide ((X.deleteEdges {d.edge}).Reachable d.fst t)

private theorem ends_of_trail_across_edge {x y : T} (p : X.Walk x y) (trail : p.IsTrail)
    (d : X.Dart) (mem : d.edge∈p.edges) :
    let Y := X.deleteEdges {d.edge}
    (Y.Reachable d.fst x ∧ Y.Reachable d.snd y) ∨ (Y.Reachable d.snd x ∧ Y.Reachable d.fst y) := by
  induction p with
  | nil => exact (List.not_mem_nil mem).elim
  | @cons x z y e path ih =>
    have nodup : (s(x,z)::path.edges).Nodup := trail.edges_nodup
    rcases List.mem_cons.mp mem with hit|other
    · have avoid : d.edge∉path.edges := hit ▸ (List.nodup_cons.mp nodup).1
      have near : (X.deleteEdges {d.edge}).Reachable z y := ⟨path.toDeleteEdge _ avoid⟩
      rcases Sym2.eq_iff.mp (show s(d.fst,d.snd)=s(x,z) from hit) with ⟨l,r⟩|⟨l,r⟩
      · exact .inl ⟨by rw [l],by rw [r]; exact near⟩
      · exact .inr ⟨by rw [r],by rw [l]; exact near⟩
    · have neq : s(x,z)≠d.edge := by
        intro eq
        exact (List.nodup_cons.mp nodup).1 (eq ▸ other)
      have step : (X.deleteEdges {d.edge}).Adj x z := deleteEdges_adj.mpr ⟨e,by simpa using neq⟩
      rcases ih (show path.IsTrail from ⟨(List.nodup_cons.mp nodup).2⟩) other with ⟨l,r⟩|⟨l,r⟩
      · exact .inl ⟨l.trans step.reachable.symm,r⟩
      · exact .inr ⟨l.trans step.reachable.symm,r⟩

theorem transverse_wall_separates_path_ends (tree : X.IsTree) {x y : T} (p : X.Walk x y)
    (simple : p.IsPath) (d : X.Dart) (mem : d.edge∈p.edges) : transverseSign d x≠transverseSign d y := by
  classical
  have bridge : X.IsBridge d.edge := (isAcyclic_iff_forall_isBridge.mp tree.isAcyclic) d.edge_mem
  have disconnected := isBridge_iff.mp bridge
  rcases ends_of_trail_across_edge p simple.isTrail d mem with ⟨l,r⟩|⟨l,r⟩
  · have no : ¬ (X.deleteEdges {d.edge}).Reachable d.fst y := fun h => disconnected (h.trans r.symm)
    simp [transverseSign,l,no]
  · have no : ¬ (X.deleteEdges {d.edge}).Reachable d.fst x := fun h => disconnected (h.trans l.symm)
    simp [transverseSign,r,no]

theorem transverse_walls_dominate_tree_distance (tree : X.IsTree) (side : W→V→Bool) (project : V→T)
    (embed : X.Dart ↪ W)
    (read : ∀ d x,side (embed d) x=transverseSign d (project x))
    (finite : ∀ x y,(physicalSeparators side x y).Finite) (x y : V) :
    X.dist (project x) (project y)≤(physicalSeparators side x y).ncard := by
  classical
  obtain ⟨p,simple,len⟩ := tree.connected.exists_path_of_dist (project x) (project y)
  have darts := Walk.darts_nodup_of_support_nodup simple.support_nodup
  have count : p.darts.toFinset.card=p.length := (List.toFinset_card_of_nodup darts).trans p.length_darts
  let f := (p.darts.toFinset).map embed
  have sub : (↑f : Set W)⊆physicalSeparators side x y := by
    intro w hw
    obtain ⟨d,hd,rfl⟩ := Finset.mem_map.mp hw
    have member : d.edge∈p.edges := by
      rw [p.edges_eq_map_darts]
      exact List.mem_map_of_mem (List.mem_toFinset.mp hd)
    change side (embed d) x≠side (embed d) y
    rw [read,read]
    exact transverse_wall_separates_path_ends tree p simple d member
  have ncard := Set.ncard_le_ncard sub (finite x y)
  rw [Set.ncard_coe_finset,show f.card=p.length from (Finset.card_map ..).trans count,len] at ncard
  exact ncard

end
end WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls.transverse_walls_dominate_tree_distance
