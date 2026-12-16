import WellNestedWordProblem.MalnormalSpecialQuotients.TransverseWallTrace

/-! The forward sides of successive darts on a tree path are
nested. This orders their first crossing along every ambient
word geodesic whose endpoints project to the ends of that path. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

open SimpleGraph
noncomputable section

variable {V : Type} {X : SimpleGraph V}

private theorem transverse_true_iff (d : X.Dart) (x : V) :
    transverseSign d x=true ↔ (X.deleteEdges {d.edge}).Reachable d.fst x := by
  classical
  simp [transverseSign]

private theorem transverse_sign_on_avoiding_edge (d : X.Dart) {x y : V} (e : X.Adj x y)
    (different : s(x,y)≠d.edge) : transverseSign d x=transverseSign d y :=
  transverse_sign_reachable d (deleteEdges_adj.mpr ⟨e,by simpa using different⟩).reachable

theorem transverse_true_of_later_dart_of_adjacent
    (tree : X.IsTree) (d e : X.Dart) (meet : d.snd=e.fst) (apart : d.edge≠e.edge)
    (t : V) (inside : transverseSign d t=true) : transverseSign e t=true := by
  have blocked (u : V) (side : (X.deleteEdges {d.edge}).Reachable d.fst u) :
      u≠e.fst ∧ u≠e.snd := by
    have sign := (transverse_true_iff d u).mpr side
    have next : transverseSign d e.fst=transverseSign d e.snd :=
      transverse_sign_on_avoiding_edge d e.adj apart.symm
    have first : transverseSign d e.fst=false := meet ▸ (transverse_sign_at_endpoints tree d).2
    have last : transverseSign d e.snd=false := next.symm.trans first
    exact ⟨fun h=>Bool.noConfusion (sign.symm.trans (h ▸ first)),fun h=>Bool.noConfusion (sign.symm.trans (h ▸ last))⟩
  let Y := X.deleteEdges {d.edge}
  let Z := X.deleteEdges {e.edge}
  have transfer {x y : V} (p : Y.Walk x y) (start : Y.Reachable d.fst x) : Z.Reachable x y := by
    induction p with
    | nil => exact .rfl
    | @cons u v w across tail ih =>
      have read := deleteEdges_adj.mp across
      have keep : Z.Adj u v := by
        apply deleteEdges_adj.mpr
        refine ⟨read.1,?_⟩
        intro hit
        have eq : s(u,v)=s(e.fst,e.snd) := Set.mem_singleton_iff.mp hit
        rcases Sym2.eq_iff.mp eq with ⟨h,_⟩|⟨h,_⟩
        · exact (blocked u start).1 h
        · exact (blocked u start).2 h
      exact keep.reachable.trans (ih (start.trans across.reachable))
  have atFirst : transverseSign e d.fst=true := by
    have edge := transverse_sign_on_avoiding_edge e d.adj apart
    rw [edge,meet]
    exact (transverse_sign_at_endpoints tree e).1
  have route : Y.Reachable d.fst t := (transverse_true_iff d t).mp inside
  exact (transverse_true_iff e t).mpr ((transverse_true_iff e d.fst).mp atFirst |>.trans
    (transfer route.some .rfl))

theorem forward_darts_read_tree_path (tree : X.IsTree) {x y : V} (p : X.Walk x y) (simple : p.IsPath) :
    ∀ d∈p.darts,transverseSign d x=true ∧ transverseSign d y=false := by
  induction p with
  | nil => simp
  | @cons x z y e tail ih =>
    have trail := simple.isTrail.edges_nodup
    have noHead : s(x,z)∉tail.edges := (List.nodup_cons.mp trail).1
    have tailSimple : tail.IsPath := by
      rw [Walk.isPath_def] at simple ⊢
      exact (List.nodup_cons.mp simple).2
    intro d member
    rw [Walk.darts_cons] at member
    rcases List.mem_cons.mp member with rfl|inTail
    · let first : X.Dart := ⟨(x,z),e⟩
      have free : first.edge∉tail.edges := noHead
      have ends := transverse_sign_at_endpoints tree first
      have follow := transverse_sign_reachable first ⟨tail.toDeleteEdge _ free⟩
      exact ⟨ends.1,follow.symm.trans ends.2⟩
    · have read : d.edge∈tail.edges := by
        rw [tail.edges_eq_map_darts]
        exact List.mem_map_of_mem inTail
      have apart : s(x,z)≠d.edge := fun h=>noHead (h ▸ read)
      obtain ⟨atZ,last⟩ := ih tailSimple d inTail
      exact ⟨(transverse_sign_on_avoiding_edge d e apart).trans atZ,last⟩

theorem path_darts_forward_sides_nested (tree : X.IsTree) {x y : V}
    (p : X.Walk x y) (simple : p.IsPath) :
    p.darts.Pairwise (fun d e => ∀ t,transverseSign d t=true → transverseSign e t=true) := by
  induction p with
  | nil => exact .nil
  | @cons x z y e tail ih =>
    have trail := simple.isTrail.edges_nodup
    have noHead : s(x,z)∉tail.edges := (List.nodup_cons.mp trail).1
    have tailSimple : tail.IsPath := by
      rw [Walk.isPath_def] at simple ⊢
      exact (List.nodup_cons.mp simple).2
    have nested := ih tailSimple
    rw [Walk.darts_cons]
    refine List.pairwise_cons.mpr ⟨?_,nested⟩
    intro d member t inside
    cases tail with
    | nil => simp at member
    | @cons z b y f rest =>
      let first : X.Dart := ⟨(x,z),e⟩
      let second : X.Dart := ⟨(z,b),f⟩
      have apart : first.edge≠second.edge := by
        intro h
        apply noHead
        change first.edge∈second.edge::rest.edges
        rw [h]
        exact List.mem_cons_self
      have firstToSecond := transverse_true_of_later_dart_of_adjacent tree first second rfl apart t inside
      rw [Walk.darts_cons] at member nested
      rcases List.mem_cons.mp member with rfl|inRest
      · exact firstToSecond
      · exact (List.pairwise_cons.mp nested).1 d inRest t firstToSecond

end
end WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls.path_darts_forward_sides_nested
