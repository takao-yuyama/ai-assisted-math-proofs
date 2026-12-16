import WellNestedWordProblem.FiniteCyclicHierarchy.Orientation

/-! The sides of tree edges and orientations from tree automorphisms.
A fixed-point-free automorphism without inversions directs each vertex
toward its image. -/

namespace WellNestedWordProblem.FiniteCyclicHierarchy.TreeOrientation

open SimpleGraph
variable {V : Type} {X : SimpleGraph V}

def shore (e : X.Dart) (v : V) : Prop :=
  (X.deleteEdges {e.edge}).Reachable e.fst v

theorem shore_source (e : X.Dart) : shore e e.fst := .rfl

theorem shore_const {e : X.Dart} {x y : V} (step : X.Adj x y) (ne : s(x, y) ≠ e.edge) :
    shore e x ↔ shore e y := by
  have h : (X.deleteEdges {e.edge}).Adj x y := deleteEdges_adj.mpr ⟨step, ne⟩
  exact ⟨fun hx => hx.trans h.reachable, fun hy => hy.trans h.symm.reachable⟩

theorem shore_opposite (tree : X.IsTree) (e : X.Dart) (v : V) :
    shore e.symm v ↔ ¬ shore e v := by
  have separate (left : shore e v) (right : shore e.symm v) : False := by
    have right' : (X.deleteEdges {e.edge}).Reachable e.snd v := by
      change (X.deleteEdges {e.symm.edge}).Reachable e.snd v at right
      rwa [Dart.edge_symm] at right
    exact (isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp tree.isAcyclic e.adj))
      (left.trans right'.symm)
  have among {x y : V} (p : X.Walk x y) (start : shore e x ∨ shore e.symm x) :
      shore e y ∨ shore e.symm y := by
    induction p with
    | nil => exact start
    | @cons x y z adj p ih =>
      by_cases equal : s(x, y) = e.edge
      · rcases Sym2.eq_iff.mp equal with ⟨_, endAt⟩ | ⟨_, endAt⟩
        · exact ih (Or.inr (endAt.symm ▸ shore_source e.symm))
        · exact ih (Or.inl (endAt.symm ▸ shore_source e))
      · exact ih (start.imp (shore_const adj equal).mp
          (shore_const adj (e.edge_symm.symm ▸ equal)).mp)
  obtain ⟨p⟩ := tree.connected e.fst v
  exact ⟨fun h left => separate left h,
    fun h => (among p (Or.inl (shore_source e))).resolve_left h⟩

private theorem different_branches (tree : X.IsTree) {x y z b : V}
    (xy : X.Adj x y) (xz : X.Adj x z) (ne : y ≠ z)
    (atY : shore (⟨(x, y), xy⟩ : X.Dart).symm b) :
    shore (⟨(x, z), xz⟩ : X.Dart) b := by
  let e : X.Dart := ⟨(x, y), xy⟩
  let d : X.Dart := ⟨(x, z), xz⟩
  let Y := X.deleteEdges {e.edge}
  let Z := X.deleteEdges {d.edge}
  have notX (v : V) (inside : shore e.symm v) : v ≠ x := by
    intro eq
    exact (shore_opposite tree e x).mp (eq ▸ inside) (shore_source e)
  have keep {u v : V} (p : Y.Walk u v) (inside : shore e.symm u) : Z.Reachable u v := by
    induction p with
    | nil => exact .rfl
    | @cons u w v step p ih =>
      have toW : shore e.symm w := inside.trans (by
        simpa only [Dart.edge_symm] using step.reachable)
      have uv := deleteEdges_adj.mp step
      have untouched : s(u, w) ≠ d.edge := by
        intro equal
        rcases Sym2.eq_iff.mp equal with ⟨atX, _⟩ | ⟨_, atX⟩
        · exact notX u inside atX
        · exact notX w toW atX
      exact (deleteEdges_adj.mpr ⟨uv.1, untouched⟩).reachable.trans (ih toW)
  have route : Y.Reachable y b := by
    change (X.deleteEdges {e.symm.edge}).Reachable y b at atY
    rwa [Dart.edge_symm] at atY
  have edge : Z.Adj x y := deleteEdges_adj.mpr ⟨xy, fun eq =>
    (Sym2.eq_iff.mp eq).elim (fun h => ne h.2) (fun h => xy.ne h.2.symm)⟩
  exact edge.reachable.trans (keep route.some (shore_source e.symm))

/-- Direct every edge toward the side that contains the selected vertex. -/
def point (tree : X.IsTree) (b : V) : TreeOrientation X where
  forward x y := ∃ h : X.Adj x y, shore (⟨(x, y), h⟩ : X.Dart).symm b
  adjacent {_ _} h := h.choose
  single := by
    rintro x y z ⟨xy, left⟩ ⟨xz, right⟩
    by_contra ne
    exact (shore_opposite tree ⟨(x, z), xz⟩ b).mp right (different_branches tree xy xz ne left)
  opposite := by
    intro x y adj
    let e : X.Dart := ⟨(x, y), adj⟩
    have eq : shore e.symm b ↔ ¬ shore e b := shore_opposite tree e b
    exact ⟨fun ⟨_, h⟩ ⟨_, k⟩ => eq.mp h k, fun h => ⟨adj, eq.mpr (fun k => h ⟨adj.symm, k⟩)⟩⟩

theorem point_sink (tree : X.IsTree) (b : V) : (point tree b).Sink b := by
  rintro y ⟨adj, goes⟩
  exact (shore_opposite tree ⟨(b, y), adj⟩ b).mp goes (shore_source _)

theorem point_has_forward (tree : X.IsTree) {x b : V} (different : x ≠ b) :
    ∃ y, (point tree b).forward x y := by
  obtain ⟨p, simple⟩ := tree.connected.exists_isPath x b
  cases p with
  | nil => exact (different rfl).elim
  | @cons x y z adj p =>
    let e : X.Dart := ⟨(x, y), adj⟩
    have avoids : e.edge ∉ p.edges := by
      intro hit
      exact ((Walk.cons_isPath_iff adj p).mp simple).2 (p.fst_mem_support_of_mem_edges hit)
    have reaches : (X.deleteEdges {e.edge}).Reachable y b := ⟨p.toDeleteEdge e.edge avoids⟩
    refine ⟨y, adj, ?_⟩
    change (X.deleteEdges {e.symm.edge}).Reachable y b
    rwa [Dart.edge_symm]

theorem point_injective (tree : X.IsTree) : Function.Injective (point tree) := by
  intro x y eq
  exact (point tree x).sink_unique tree (point_sink tree x) (eq.symm ▸ point_sink tree y)

/-- If an automorphism fixes no vertex and inverts no edge, directions
toward the images are coherent and have no sink. -/
def towardImage (tree : X.IsTree) (f : X →g X) (fixed : ∀ x, f x ≠ x)
    (no : ∀ x y, X.Adj x y → f x = y → f y ≠ x) : TreeOrientation X where
  forward x y := (point tree (f x)).forward x y
  adjacent {_ _} h := (point tree _).adjacent h
  single {_ _ _} h k := (point tree _).single h k
  opposite := by
    intro x y adj
    let e : X.Dart := ⟨(x, y), adj⟩
    have distinct : s(f x, f y) ≠ e.edge := by
      intro same
      rcases Sym2.eq_iff.mp same with ⟨atX, _⟩ | ⟨atY, atX⟩
      · exact fixed x atX
      · exact no x y adj atY atX
    have sameSide := shore_const (e := e) (f.map_adj adj) distinct
    have opposite := shore_opposite tree e (f x)
    exact ⟨fun ⟨_, goes⟩ ⟨_, back⟩ => opposite.mp goes (sameSide.mpr back),
      fun h => ⟨adj, opposite.mpr (fun left => h ⟨adj.symm, sameSide.mp left⟩)⟩⟩

theorem toward_image_no_sink (tree : X.IsTree) (f : X →g X) (fixed : ∀ x, f x ≠ x)
    (no : ∀ x y, X.Adj x y → f x = y → f y ≠ x) (x : V) :
    ∃ y, (towardImage tree f fixed no).forward x y :=
  point_has_forward tree (fixed x).symm

end WellNestedWordProblem.FiniteCyclicHierarchy.TreeOrientation

#print axioms WellNestedWordProblem.FiniteCyclicHierarchy.TreeOrientation.toward_image_no_sink
