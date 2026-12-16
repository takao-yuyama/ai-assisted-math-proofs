import WellNestedWordProblem.FiniteCyclicHierarchy.Orientation

/-! Two orientations determine a corridor in the target tree. Its
edges separate the two orientations. Its vertices are exactly those
at which the orientations have no common outgoing edge. -/

namespace WellNestedWordProblem.FiniteCyclicHierarchy.TreeOrientation

open SimpleGraph
variable {V : Type} {X : SimpleGraph V} (A B : TreeOrientation X)

def Between (v : V) : Prop := ∀ w, A.forward v w → ¬ B.forward v w

theorem between_comm {v : V} : A.Between B v ↔ B.Between A v :=
  ⟨fun h w hb ha => h w ha hb, fun h w ha hb => h w hb ha⟩

theorem between_of_separating {v w : V} (a : A.forward v w) (b : ¬ B.forward v w) :
    A.Between B v := by
  intro z av bv
  exact b (A.single av a ▸ bv)

theorem between_next {v w : V} (here : A.Between B v) (step : A.forward v w) :
    A.Between B w := by
  have reverse := (B.opposite (A.adjacent step).symm).mpr (here w step)
  exact between_comm B A |>.mp
    (B.between_of_separating A reverse ((A.opposite (A.adjacent step)).mp step))

theorem exists_between (same : A = B → ∃ v, A.Sink v) : ∃ v, A.Between B v := by
  classical
  by_cases eq : A = B
  · obtain ⟨v, stopped⟩ := same eq
    exact ⟨v, fun w h => (stopped w h).elim⟩
  · have diff : ∃ v w, ¬ (A.forward v w ↔ B.forward v w) := by
      by_contra none
      apply eq
      apply TreeOrientation.ext
      funext v w
      apply propext
      exact Classical.not_not.mp (fun eq => none ⟨v, w, eq⟩)
    obtain ⟨v, w, differs⟩ := diff
    by_cases direct : A.forward v w
    · exact ⟨v, A.between_of_separating B direct (fun h => differs ⟨fun _ => h, fun _ => direct⟩)⟩
    · have other : B.forward v w := Classical.byContradiction (fun no =>
        differs ⟨fun h => (direct h).elim, fun h => (no h).elim⟩)
      exact ⟨v, (between_comm A B).mpr (B.between_of_separating A other direct)⟩

def corridor : SimpleGraph {v // A.Between B v} where
  Adj v w := A.forward v.val w.val ∨ B.forward v.val w.val
  symm := by
    constructor
    rintro v w (f|f)
    · exact Or.inr ((B.opposite (A.adjacent f).symm).mpr (v.property w.val f))
    · exact Or.inl ((A.opposite (B.adjacent f).symm).mpr ((between_comm A B).mp v.property _ f))
  loopless := ⟨fun _ h => h.elim (fun f => (A.adjacent f).ne rfl)
    (fun f => (B.adjacent f).ne rfl)⟩

private theorem along {v w : V} (p : X.Walk v w) (follows : A.Follows p)
    (start : A.Between B v) :
    ∃ finish : A.Between B w,
      (A.corridor B).Reachable (⟨v, start⟩ : {u // A.Between B u}) ⟨w, finish⟩ := by
  induction p with
  | nil => exact ⟨start, .rfl⟩
  | @cons x y z adj p ih =>
    have next : A.forward x y := follows ⟨(x, y), adj⟩ (by simp)
    have atY := A.between_next B start next
    obtain ⟨atZ, rest⟩ := ih (fun e he => follows e (List.mem_cons_of_mem _ he)) atY
    have edge : (A.corridor B).Adj ⟨x, start⟩ ⟨y, atY⟩ := Or.inl next
    exact ⟨atZ, edge.reachable.trans rest⟩

theorem corridor_preconnected (tree : X.IsTree) : (A.corridor B).Preconnected := by
  intro v w
  obtain ⟨i, j, meet⟩ := A.rays_meet tree v.val w.val
  obtain ⟨p, forward, _⟩ := A.walk_ray v.val i
  obtain ⟨q, backup, _⟩ := A.walk_ray w.val j
  obtain ⟨atP, first⟩ := A.along B p forward v.property
  obtain ⟨atQ, second⟩ := A.along B q backup w.property
  have pointEq : (⟨A.ray v.val i, atP⟩ : {u // A.Between B u}) = ⟨A.ray w.val j, atQ⟩ :=
    Subtype.ext meet
  exact first.trans (pointEq.symm ▸ second.symm)

theorem median_between {v : V} (C : TreeOrientation X) (m : A.Median B C v) :
    A.Between B v ∧ B.Between C v ∧ C.Between A v :=
  ⟨fun w h j => m w (Or.inl ⟨h, j⟩),
    fun w h j => m w (Or.inr (Or.inl ⟨h, j⟩)),
    fun w h j => m w (Or.inr (Or.inr ⟨h, j⟩))⟩

end WellNestedWordProblem.FiniteCyclicHierarchy.TreeOrientation

#print axioms WellNestedWordProblem.FiniteCyclicHierarchy.TreeOrientation.corridor_preconnected
