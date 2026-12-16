import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinConnectedWallParity
import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinRobustWallCuts
import WellNestedWordProblem.CubicalGeometry.TreeWallsFiniteStabilizers

/-! The distance from either end of a wall edge recovers its two
halfspaces. This reads a physical cut without choosing coordinates
for it, so isometries can transport the cut. -/
namespace WellNestedWordProblem.Geometry.Walls

open WellNestedWordProblem.Geometry.TriangleCore
noncomputable section

variable {V W : Type} {D : Distance V} (side : W→V→Bool)

theorem separator_count_le_distance (geo : Geodesic D)
    (finite : ∀ x y,(physicalSeparators side x y).Finite)
    (unit : ∀ x y,D.d x y=1 → (physicalSeparators side x y).ncard≤1)
    (x y : V) : (physicalSeparators side x y).ncard≤D.d x y := by
  obtain ⟨p,first,last,length⟩ := geo x y
  have bound (i : ℕ) (hi : i≤p.n) : (physicalSeparators side (p.v 0) (p.v i)).ncard ≤ i := by
    induction i with
    | zero =>
      have eq : physicalSeparators side (p.v 0) (p.v 0)=∅ := by ext w; simp [physicalSeparators]
      rw [eq,Set.ncard_empty]
    | succ i ih =>
      have less : i≤p.n := by omega
      have step : D.d (p.v i) (p.v (i+1))=1 := by rw [p.iso i (i+1) (by omega) hi];omega
      exact (physical_wall_triangle side finite (p.v 0) (p.v i) (p.v (i+1))).trans
        (Nat.add_le_add (ih less) (unit _ _ step))
  have same := bound p.n le_rfl
  change (physicalSeparators side p.first p.last).ncard≤p.n at same
  rwa [first,last,length] at same

theorem closer_to_same_side_at_wall_edge
    (finite : ∀ x y,(physicalSeparators side x y).Finite)
    (reads : ∀ x y,D.d x y=(physicalSeparators side x y).ncard)
    {u v : V} {w : W} (edge : physicalSeparators side u v={w}) (x : V) :
    side w x=side w u ↔ D.d x u<D.d x v := by
  classical
  have changeSide : side w u≠side w v := by
    change w∈physicalSeparators side u v
    rw [edge]
    exact Set.mem_singleton _
  have other {z : W} (notWall : z≠w) : side z u=side z v := by
    by_contra different
    apply notWall
    change z∈physicalSeparators side u v at different
    rwa [edge,Set.mem_singleton_iff] at different
  have next (a b : V) (sides : side w a≠side w b)
      (same_others : ∀ z, z≠w → side z a=side z b)
      (same : side w x=side w a) :
      (physicalSeparators side x b).ncard=(physicalSeparators side x a).ncard+1 := by
    have eq : physicalSeparators side x b=insert w (physicalSeparators side x a) := by
      ext z
      by_cases zWall : z=w
      · subst z
        exact ⟨fun _=>Set.mem_insert w _,fun _=>fun h=>sides (same.symm.trans h)⟩
      · change (side z x≠side z b) ↔ z∈insert w (physicalSeparators side x a)
        rw [←same_others z zWall,Set.mem_insert_iff]
        exact ⟨fun h=>.inr h,fun h=>h.elim (fun eq=>(zWall eq).elim) id⟩
    rw [eq]
    exact Set.ncard_insert_of_notMem (show w∉physicalSeparators side x a from fun h=>h same) (finite x a)
  by_cases same : side w x=side w u
  · exact iff_of_true same (by rw [reads,reads,next u v changeSide (fun _=>other) same];omega)
  · have different : side w x=side w v := by
      cases hx : side w x <;> cases hu : side w u <;> cases hv : side w v <;> simp_all
    have rev := next v u changeSide.symm (fun _ ne=>(other ne).symm) different
    exact iff_of_false same (by rw [reads,reads,rev];omega)

end
end WellNestedWordProblem.Geometry.Walls

namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Walls WellNestedWordProblem.Geometry.TriangleCore
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.MalnormalSpecialQuotients.Development

noncomputable section

variable {L V : Type} {E : L→L→Prop} {X : Local E V} {o : V}

theorem developed_artin_metric_is_separator_count [Fintype L] [Finite V] (ir : ∀ a,¬E a a)
    (x y : sites X o) :
    (metric X o).d x y=(physicalSeparators (developedArtinSign (X:=X) (o:=o)) x y).ncard := by
  apply Nat.le_antisymm (native_artin_separators_dominate_distance ir x.val y.val)
  apply separator_count_le_distance (developedArtinSign (X:=X) (o:=o)) (geodesic X o) (fun u v=>finitely_many_native_artin_separators u.val v.val)
  intro u v step
  obtain ⟨a,d,⟨l,r⟩|⟨l,r⟩⟩ := developed_metric_unit_is_native_edge step
  · rw [←l,←r,developed_artin_edge_crosses_its_wall (⟨a,d⟩ : ArtinDevelopedEdge X o)]
    simp
  · have same : physicalSeparators (developedArtinSign (X:=X) (o:=o)) u v=
        physicalSeparators (developedArtinSign (X:=X) (o:=o)) d.initial d.terminal := by
      ext w
      change (developedArtinSign w u≠developedArtinSign w v) ↔ _
      rw [←l,←r]
      exact ne_comm
    rw [same,developed_artin_edge_crosses_its_wall (⟨a,d⟩ : ArtinDevelopedEdge X o)]
    simp

theorem developed_artin_wall_side_is_closer_side [Fintype L] [Finite V] (ir : ∀ a,¬E a a)
    (e : ArtinDevelopedEdge X o) (x : sites X o) :
    developedArtinSign e.2.physicalWall x=developedArtinSign e.2.physicalWall e.2.initial ↔
      (metric X o).d x e.2.initial<(metric X o).d x e.2.terminal :=
  closer_to_same_side_at_wall_edge developedArtinSign
    (fun u v=>finitely_many_native_artin_separators u.val v.val)
    (developed_artin_metric_is_separator_count ir) (developed_artin_edge_crosses_its_wall e) x

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.Geometry.Walls.closer_to_same_side_at_wall_edge
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.developed_artin_wall_side_is_closer_side
