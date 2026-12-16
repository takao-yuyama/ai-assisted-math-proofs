import WellNestedWordProblem.RelativeSurfaceMaps.PeripheralValence

/-! Split a physical vertex along a whole component of its Whitehead
link. The two copies of a selected edge lie at different vertices and
all visits use the old copy. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.TurnPartition

open WellNestedWordProblem.GraphPair WellNestedWordProblem.GraphPair.Whitehead
open WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Spanning

variable {I E : Type} {w : Multiword I E} {G : PeripheralGraph w}

theorem preserves_noBacktracking {a : Lit G.E'} (C : TurnPartition G a)
    (reduced : G.NoBacktracking) : C.graph.NoBacktracking := by
  intro s equal
  apply reduced s
  have reads (k : Bool) : forgetDart a (C.graph.flagDart (s,k)) = G.flagDart (s,k) :=
    (congrArg (forgetDart a) (C.graph_flag (s,k))).trans (C.forget_liftFlag (s,k))
  exact (reads false).symm.trans ((congrArg (forgetDart a) equal).trans (reads true))

variable [Fintype I] {v : G.V}

private def flagAt (f : Flag G.Visit) (site : G.vertex f.1 = v) : G.Darts v :=
  ⟨G.flagDart f,f,site,rfl⟩

private theorem same_turn_component (s : G.Visit) (site : G.vertex s = v) :
    (G.localPiece v).component (flagAt (s,true) site) =
      (G.localPiece v).component (flagAt (s,false) site) := by
  let h : G.phase s ∈ G.used v := G.mem_used.mpr ⟨s,site,rfl⟩
  have ends (k : Bool) : (G.localPiece v).endpoint (G.phase s) h k = flagAt (s,k) site := by
    apply Subtype.ext
    change G.flagDart (G.visitOf v (G.phase s) h,k) = G.flagDart (s,k)
    rw [G.visit_eq _ _ _ _ site rfl]
  simpa only [ends] using (G.localPiece v).turn_component (G.phase s) h

private noncomputable def componentSide (b : G.Darts v) (d : Lit G.E') : Bool :=
  open Classical in decide (∃ e : G.Darts v, e.val = d ∧
    (G.localPiece v).component e = (G.localPiece v).component b)

private theorem componentSide_true (b d : G.Darts v) :
    componentSide b d.val = true ↔ (G.localPiece v).component d = (G.localPiece v).component b := by
  classical
  unfold componentSide
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨e,eq,within⟩
    exact (congrArg (G.localPiece v).component (Subtype.ext eq)).symm.trans within
  · intro within
    exact ⟨d,rfl,within⟩

private theorem componentSide_turn (b : G.Darts v) (s : G.Visit) (site : G.vertex s = v) :
    componentSide b (G.flagDart (s,true)) = componentSide b (G.flagDart (s,false)) := by
  change componentSide b (flagAt (s,true) site).val = componentSide b (flagAt (s,false) site).val
  apply Bool.eq_iff_iff.mpr
  rw [componentSide_true,componentSide_true,same_turn_component s site]

/-- Colour an entire Whitehead component separately. Every turn is
monochromatic, including the turns using the edge to be duplicated. -/
noncomputable def byComponent (a b : G.Darts v) : TurnPartition G a.val where
  side := componentSide b
  agrees s site _ _ := componentSide_turn b s (site.trans (G.dart_origin v a))

variable (a b : G.Darts v)

local notation "C" => byComponent a b

private theorem component_copy_color {f : Flag G.Visit} (hit : G.flagDart f = a.val) :
    (C).copyColor f = (C).side a.val := by
  have site : G.vertex f.1 = v :=
    (G.flag_origin f).symm.trans ((congrArg (initialEnd G.src G.dst) hit).trans (G.dart_origin v a))
  calc
    _ = (C).side (G.flagDart (turnMate f)) := (C).copyColor_at f hit
    _ = (C).side (G.flagDart f) := by
      rcases f with ⟨s,k⟩
      cases k
      · exact componentSide_turn b s site
      · exact (componentSide_turn b s site).symm
    _ = _ := congrArg (C).side hit

private theorem component_turn_color (f : Flag G.Visit) :
    (C).turnColor f = (C).side (G.flagDart f) := by
  classical
  by_cases hit : G.flagDart f = a.val
  · rw [turnColor,ite_eq_left hit]
    exact ((C).copyColor_at f hit).symm.trans
      ((component_copy_color a b hit).trans (congrArg (C).side hit).symm)
  · rw [turnColor,ite_eq_right hit]

private theorem old_color (different : (G.localPiece v).component a ≠ (G.localPiece v).component b) :
    (C).side a.val = false :=
  Bool.eq_false_of_not_eq_true (fun h => different ((componentSide_true b a).mp h))

private theorem any_copy_color (f : Flag G.Visit) (edge : (G.flagDart f).1 = a.val.1) :
    (C).copyColor f = (C).side a.val := by
  rcases signs (x := a.val) (y := G.flagDart f) edge with hit | reversed
  · exact component_copy_color a b hit
  · rw [← (C).copyColor_cross f]
    apply component_copy_color
    rw [G.flag_cross,reversed,flip_twice]

/-- No peripheral visit traverses the extra copy at a separation of
two different Whitehead components. -/
theorem component_extra_unread
    (different : (G.localPiece v).component a ≠ (G.localPiece v).component b) (s : (C).graph.Visit) :
    ((C).graph.dart s).1 ≠ (none : Option G.E') := by
  classical
  change ((C).liftFlag (s,true)).1 ≠ none
  by_cases edge : (G.flagDart (s,true)).1 = a.val.1
  · have color := (any_copy_color a b (s,true) edge).trans (old_color a b different)
    simp [liftFlag,edge,color]
  · rw [(C).lift_away (s,true) edge]
    exact Option.some_ne_none _

open Classical in
private theorem component_vertex (f : Flag G.Visit) :
    (C).graph.vertex f.1 =
      if G.vertex f.1 = v ∧ (C).side (G.flagDart f) = true then none else some (G.vertex f.1) := by
  have place : (C).graph.vertex f.1 = (C).vertexAt ((C).liftFlag f) :=
    (((C).graph.flag_origin f).symm.trans ((C).initialEnd_at ((C).graph.flagDart f))).trans
      (congrArg (C).vertexAt ((C).graph_flag f))
  have side := congrArg (fun k : Bool => if G.vertex f.1 = G.splitSite a.val ∧ k = true then
    none else some (G.vertex f.1)) (component_turn_color a b f)
  have site := congrArg (fun x : G.V => if G.vertex f.1 = x ∧ (C).side (G.flagDart f) = true then
    none else some (G.vertex f.1)) (G.dart_origin v a)
  exact (place.trans ((C).flag_vertexAt f)).trans (side.trans site)

/-- The two separated vertices are still visited. The two chosen
darts give a visit on each side, and every other vertex retains its visits. -/
theorem component_vertices_visited
    (different : (G.localPiece v).component a ≠ (G.localPiece v).component b)
    (visited : ∀ u : G.V, ∃ s, G.vertex s = u) (u : (C).graph.V) :
    ∃ s, (C).graph.vertex s = u := by
  classical
  change Option G.V at u
  cases u with
  | none =>
    obtain ⟨f,site,read⟩ := b.property
    have colored : (C).side b.val = true := (componentSide_true b b).mpr rfl
    refine ⟨f.1,?_⟩
    simpa [site,read,colored] using component_vertex a b f
  | some x =>
    by_cases atSplit : x = v
    · subst x
      obtain ⟨f,site,read⟩ := a.property
      refine ⟨f.1,?_⟩
      simpa [site,read,old_color a b different] using component_vertex a b f
    · obtain ⟨s,site⟩ := visited x
      refine ⟨s,?_⟩
      simpa only [site,atSplit,false_and,ite_false] using component_vertex a b (s,true)

end WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.TurnPartition

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.TurnPartition.preserves_noBacktracking
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.TurnPartition.component_extra_unread
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.TurnPartition.component_vertices_visited
