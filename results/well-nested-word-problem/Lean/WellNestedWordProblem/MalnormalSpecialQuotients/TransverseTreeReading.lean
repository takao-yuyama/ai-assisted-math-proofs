import WellNestedWordProblem.MalnormalSpecialQuotients.TransverseWallTrace
import WellNestedWordProblem.CubicalGeometry.CrossingWallCorners

/-! The transverse walls read an actual vertex of the Bass–Serre
tree at every vertex of the principal dual. Changing one wall
either leaves this vertex fixed or traverses the corresponding
tree edge. Distinct transverse traces suffice even when the
marked group orbit omits some vertices of the tree. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

open SimpleGraph WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Walls WellNestedWordProblem.Geometry.Walls.CubicalCenter
open MullerSchupp.GroupComparisons (GroupLaw)
attribute [local instance] Electric.Combing.toGroup
set_option maxHeartbeats 2800000
noncomputable section

variable {T : Type} {X : SimpleGraph T}

private theorem reachable_of_transverse_sign (d : X.Dart) {x : T} (side : transverseSign d x=true) :
    (X.deleteEdges {d.edge}).Reachable d.fst x := by
  classical
  exact of_decide_eq_true side

private theorem reachable_of_opposite_transverse_sign (tree : X.IsTree) (d : X.Dart) {x : T}
    (side : transverseSign d x=false) : (X.deleteEdges {d.edge}).Reachable d.snd x := by
  have h : transverseSign d.symm x=true := by rw [transverse_sign_on_reverse tree d,side];rfl
  have r := reachable_of_transverse_sign d.symm h
  change (X.deleteEdges {d.symm.edge}).Reachable d.snd x at r
  rwa [Dart.edge_symm] at r

private theorem opposite_path_avoids_near_edge (d e : X.Dart) (near : transverseSign d e.fst=true)
    {a b : T} (p : (X.deleteEdges {d.edge}).Walk a b) (away : transverseSign d a=false) :
    (X.deleteEdges {e.edge}).Reachable a b := by
  induction p with
  | nil => exact .rfl
  | @cons a b c ab path ih =>
    have offB : transverseSign d b=false := (transverse_sign_reachable d ab.reachable).symm.trans away
    have kept : s(a,b)≠e.edge := by
      intro same
      rcases Sym2.eq_iff.mp same with ⟨atA,_⟩|⟨_,atB⟩
      · rw [atA,near] at away
        exact Bool.noConfusion away
      · rw [atB,near] at offB
        exact Bool.noConfusion offB
    have safe : (X.deleteEdges {e.edge}).Adj a b := deleteEdges_adj.mpr
      ⟨(deleteEdges_adj.mp ab).1,fun h=>kept (Set.mem_singleton_iff.mp h)⟩
    exact safe.reachable.trans (ih offB)

private theorem earlier_tree_side_disjoint (tree : X.IsTree) (d : X.Dart) (x : T)
    (near : transverseSign d x=true) (off : x≠d.fst) :
    ∃ e : X.Dart,e.edge≠d.edge ∧ transverseSign e x=true ∧
      ∀ y,transverseSign d y=false→transverseSign e y=false := by
  obtain ⟨p,simple⟩ := (reachable_of_transverse_sign d near).symm.exists_isPath
  cases p with
  | nil => exact (off rfl).elim
  | @cons _ b _ ab tail =>
    let e : X.Dart := ⟨(x,b),(deleteEdges_adj.mp ab).1⟩
    have edges : e.edge≠d.edge := fun h=>(deleteEdges_adj.mp ab).2 (Set.mem_singleton_iff.mpr h)
    have start : transverseSign e x=true := (transverse_sign_at_endpoints tree e).1
    have pPath := simple.mapLe (deleteEdges_le _)
    have separates := transverse_wall_separates_path_ends tree _ pPath e (by
      rw [Walk.edges_mapLe_eq_edges]
      change s(x,b)∈s(x,b)::tail.edges
      exact List.mem_cons_self)
    have other : transverseSign e d.fst=false := by
      rw [start] at separates
      exact Bool.eq_false_of_not_eq_true (Ne.symm separates)
    have bridge : (X.deleteEdges {e.edge}).Adj d.fst d.snd :=
      deleteEdges_adj.mpr ⟨d.adj,fun h=>edges (Set.mem_singleton_iff.mp h).symm⟩
    have atEnd : transverseSign e d.snd=false :=
      (transverse_sign_reachable e bridge.reachable).symm.trans other
    refine ⟨e,edges,start,fun y far=>?_⟩
    obtain ⟨q⟩ := reachable_of_opposite_transverse_sign tree d far
    have across := opposite_path_avoids_near_edge d e near q (transverse_sign_at_endpoints tree d).2
    exact (transverse_sign_reachable e across).symm.trans atEnd

variable {G : Type} [GroupLaw G] {seeds : List (Set G)}
variable (project : G→T)

def transverseTrace (d : X.Dart) : Set G := {g | transverseSign d (project g)=true}

omit [GroupLaw G] in
theorem transverse_trace_reverse (tree : X.IsTree) (d : X.Dart) :
    transverseTrace project d.symm=(transverseTrace project d)ᶜ := by
  ext g
  change transverseSign d.symm (project g)=true ↔ ¬transverseSign d (project g)=true
  rw [transverse_sign_on_reverse tree d]
  cases transverseSign d (project g) <;> simp

def ReadsTreeVertex (v : Orientation seeds) (t : T) : Prop :=
  ∀ d : X.Dart,transverseTrace project d∈v.chosen ↔ transverseSign d t=true

theorem tree_vertex_unique_from_reading (tree : X.IsTree) {u v : T} {a : Orientation seeds}
    (hu : ReadsTreeVertex (X:=X) project a u) (hv : ReadsTreeVertex (X:=X) project a v) : u=v := by
  by_contra ne
  obtain ⟨p,path,_⟩ := tree.connected.exists_path_of_dist u v
  cases p with
  | nil => exact ne rfl
  | @cons _ y _ adj tail =>
    let d : X.Dart := ⟨(u,y),adj⟩
    have read := (hu d).symm.trans (hv d)
    have diff := transverse_wall_separates_path_ends tree _ path d (by
      change s(u,y)∈s(u,y)::tail.edges
      exact List.mem_cons_self)
    have same : transverseSign d u=transverseSign d v := Bool.eq_iff_iff.mpr read
    exact diff same

private theorem chosen_after_nontransverse_move {a b : Orientation seeds} (edge : (dualGraph seeds).Adj a b)
    (wall : Set G) (stay : wall≠discardedHalfspace edge) (stayOpp : wall≠(discardedHalfspace edge)ᶜ) :
    wall∈b.chosen ↔ wall∈a.chosen := by
  rw [chosen_after_discard edge]
  simp [stay,stayOpp]

theorem tree_reading_moves_by_one_edge (tree : X.IsTree)
    (distinct : Function.Injective (transverseTrace (X:=X) project)) {a b : Orientation seeds} {t : T}
    (atA : ReadsTreeVertex (X:=X) project a t) (edge : (dualGraph seeds).Adj a b) :
    ∃ u,ReadsTreeVertex (X:=X) project b u ∧
      ((u=t ∧ discardedHalfspace edge∉Set.range (transverseTrace (X:=X) project)) ∨
        ∃ d : X.Dart,t=d.fst ∧ u=d.snd ∧ discardedHalfspace edge=transverseTrace project d) := by
  by_cases across : discardedHalfspace edge∈Set.range (transverseTrace (X:=X) project)
  · obtain ⟨d,reads⟩ := across
    have inA : transverseTrace project d∈a.chosen := reads.symm ▸ (discarded_mem_of_edge edge).1
    have near : transverseSign d t=true := (atA d).mp inA
    have flip : (transverseTrace project d)ᶜ∈b.chosen := by
      rw [reads,chosen_after_discard edge]
      exact .inr rfl
    have sameOnDifferent (e : X.Dart) (different : e.edge≠d.edge) :
        transverseTrace project e∈b.chosen ↔ transverseTrace project e∈a.chosen := by
      apply chosen_after_nontransverse_move edge
      · intro eq
        exact different (congrArg Dart.edge (distinct (eq.trans reads.symm)))
      · intro eq
        have r : transverseTrace project e=transverseTrace project d.symm := by
          rwa [transverse_trace_reverse project tree,reads]
        exact different ((congrArg Dart.edge (distinct r)).trans d.edge_symm)
    have starts : t=d.fst := by
      by_contra off
      obtain ⟨e,different,site,avoids⟩ := earlier_tree_side_disjoint tree d t near off
      have still : transverseTrace project e∈b.chosen :=
        (sameOnDifferent e different).mpr ((atA e).mpr site)
      obtain ⟨g,sideE,sideD⟩ := b.coherent _ still _ flip
      have no : transverseSign d (project g)=false := Bool.eq_false_of_not_eq_true sideD
      change transverseSign e (project g)=true at sideE
      rw [avoids (project g) no] at sideE
      exact Bool.noConfusion sideE
    refine ⟨d.snd,?_,.inr ⟨d,starts,rfl,reads.symm⟩⟩
    intro e
    by_cases different : e.edge≠d.edge
    · have bridge : (X.deleteEdges {e.edge}).Adj d.fst d.snd :=
        deleteEdges_adj.mpr ⟨d.adj,fun h=>different (Set.mem_singleton_iff.mp h).symm⟩
      rw [sameOnDifferent e different,atA e,starts,transverse_sign_reachable e bridge.reachable]
    · have eq : e.edge=d.edge := not_ne_iff.mp different
      rcases Sym2.eq_iff.mp eq with ⟨l,r⟩|⟨l,r⟩
      · obtain rfl : e=d := Dart.ext _ _ (Prod.ext l r)
        rw [(transverse_sign_at_endpoints tree e).2]
        exact ⟨fun yes=>((discarded_mem_of_edge edge).2 (reads ▸ yes)).elim,
          fun no=>(Bool.noConfusion no)⟩
      · obtain rfl : e=d.symm := Dart.ext _ _ (Prod.ext l r)
        change _ ↔ transverseSign d.symm d.symm.fst=true
        rw [(transverse_sign_at_endpoints tree d.symm).1,transverse_trace_reverse project tree]
        exact ⟨fun _=>rfl,fun _=>flip⟩
  · refine ⟨t,?_,.inl ⟨rfl,across⟩⟩
    intro d
    have unchanged := chosen_after_nontransverse_move edge (transverseTrace project d)
      (fun h=>across ⟨d,h⟩) (by
        intro h
        apply across
        refine ⟨d.symm,?_⟩
        rw [transverse_trace_reverse project tree,h,compl_compl])
    exact unchanged.trans (atA d)

end
end WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls.tree_reading_moves_by_one_edge
