import WellNestedWordProblem.FiniteCyclicHierarchy.ResolutionGraph
import WellNestedWordProblem.FiniteCyclicHierarchy.ShoreForcing

/-! A track indicator admits a potential on the source complex. At a
local resolution vertex read that potential on the shore containing
the target-tree vertex. The value is independent of the representative. -/

namespace WellNestedWordProblem.FiniteCyclicHierarchy.Placement

open SimpleGraph
open WellNestedWordProblem.FiniteCyclicHierarchy.Complex.LocalResolution (tag port port_of_none port_of_some portCrossing color)

variable {G : Type} [Group G] {P : ActionComplex G} {S : ResolutionTree G} (L : Placement P S)

open Classical in
noncomputable def shoreColor (e : S.graph.Dart) (m : S.V) : Bool :=
  decide (TreeOrientation.shore e.symm m)

def SameShore (e : S.graph.Dart) (m : S.V) (x : P.V) : Prop :=
  L.edgeColor e x = shoreColor e m

theorem shoreColor_agrees_except {e : S.graph.Dart} {m n : S.V}
    (edge : S.graph.Adj m n) (different : s(m, n) ≠ e.edge) : shoreColor e m = shoreColor e n := by
  classical
  have eq : TreeOrientation.shore e.symm m ↔ TreeOrientation.shore e.symm n :=
    TreeOrientation.shore_const edge (by simpa only [Dart.edge_symm] using different)
  simp only [shoreColor, eq]

theorem source_shoreColor (e : S.graph.Dart) : shoreColor e e.fst = false := by
  classical
  have notRight : ¬ TreeOrientation.shore e.symm e.fst := fun h => (TreeOrientation.shore_opposite S.isTree e e.fst).mp h
    (TreeOrientation.shore_source e)
  simp [shoreColor, notRight]

theorem target_shoreColor (e : S.graph.Dart) : shoreColor e e.snd = true := by
  classical
  have right : TreeOrientation.shore e.symm e.snd := TreeOrientation.shore_source e.symm
  simp [shoreColor, right]

/-- Every source vertex on the opposite shore has the same direction
from `m` toward the chosen cut. -/
private theorem away_direction (e : S.graph.Dart) (m : S.V) :
    ∃ d : S.V, ∀ x : P.V, ¬ L.SameShore e m x → (L.route x).forward m d := by
  classical
  by_cases left : TreeOrientation.shore e m
  · obtain ⟨d, forces⟩ := TreeOrientation.forced_direction S.isTree e m left
    have bit : shoreColor e m = false := by
      have right : ¬ TreeOrientation.shore e.symm m := fun h =>
        (TreeOrientation.shore_opposite S.isTree e m).mp h left
      simp [shoreColor, right]
    refine ⟨d, fun x h => forces (L.route x) ((L.edgeColor_def e x).mp ?_)⟩
    change L.edgeColor e x ≠ shoreColor e m at h
    rw [bit] at h
    exact Bool.eq_true_of_ne_false h
  · have right := (TreeOrientation.shore_opposite S.isTree e m).mpr left
    obtain ⟨d, forces⟩ := TreeOrientation.forced_direction S.isTree e.symm m right
    have bit : shoreColor e m = true := by simp [shoreColor, right]
    refine ⟨d, fun x h => forces (L.route x) ((L.edgeColor_def e.symm x).mp ?_)⟩
    change L.edgeColor e x ≠ shoreColor e m at h
    rw [bit] at h
    rw [L.opposite_color e x, Bool.eq_false_of_ne_true h]
    rfl

theorem anchor_sameShore (e : S.graph.Dart) {m : S.V} {x : P.V} (hx : L.branch m x = none) :
    L.SameShore e m x := by
  by_contra away
  obtain ⟨d, forces⟩ := L.away_direction e m
  exact L.branch_eq_none.mp hx d (forces x away)

theorem some_endpoint_sameShore (e : S.graph.Dart) {m : S.V} {x y : P.V}
    (different : tag (L.branch m) x ≠ tag (L.branch m) y) :
    L.SameShore e m x ∨ L.SameShore e m y := by
  by_contra none
  obtain ⟨d, forces⟩ := L.away_direction e m
  obtain ⟨hx, hy⟩ := not_or.mp none
  let q : L.Direction m := ⟨d, (L.route x).adjacent (forces x hx)⟩
  have atX : L.branch m x = some q := L.branch_eq_some.mpr (forces x hx)
  have atY : L.branch m y = some q := L.branch_eq_some.mpr (forces y hy)
  exact different (by simp [tag, atX, atY])

theorem crossing_tags {m : S.V} {d : L.Direction m}
    (r : P.complex.Crossing (color (L.branch m) d)) :
    tag (L.branch m) r.source ≠ tag (L.branch m) r.target := by
  classical
  have reads (x : P.V) : color (L.branch m) d x = decide (tag (L.branch m) x = Sum.inr d) := by
    cases hx : L.branch m x <;> simp [color, tag, hx]
  intro same
  have eq : color (L.branch m) d r.source = color (L.branch m) d r.target := by rw [reads, reads, same]
  exact Bool.false_ne_true (r.from_false.symm.trans (eq.trans r.to_true))

variable {e : S.graph.Dart} (q : L.Track e)

/-- A source potential for the indicator of the specified track. -/
def IsTrackPotential (f : P.V → ZMod 2) : Prop :=
  ∀ ⦃x y⦄, P.complex.graph.Adj x y →
    f x + f y = (P.complex.trackCochain (L.edgeColor e) q).value x y

private theorem potential_sameShore {q : L.Track e} {f : P.V → ZMod 2}
    (h : L.IsTrackPotential q f) {m : S.V} {x y : P.V} (edge : P.complex.graph.Adj x y)
    (xSide : L.SameShore e m x) (ySide : L.SameShore e m y) : f x = f y := by
  have eq := (h edge).trans (P.complex.trackCochain_of_same_side (L.edgeColor e) q (xSide.trans ySide.symm))
  simpa only [add_zero] using Complex.add_eq_iff_eq_add.mp eq

private theorem potential_sameShore_in_face {q : L.Track e} {f : P.V → ZMod 2}
    (h : L.IsTrackPotential q f) {m : S.V} {x y z : P.V} (face : P.complex.face x y z)
    {a b : P.V} (inA : a = x ∨ a = y ∨ a = z) (inB : b = x ∨ b = y ∨ b = z)
    (atA : L.SameShore e m a) (atB : L.SameShore e m b) : f a = f b := by
  let xy := P.complex.side face
  let yz := P.complex.side (P.complex.rotate face)
  let zx := P.complex.side (P.complex.rotate (P.complex.rotate face))
  rcases inA with rfl | rfl | rfl <;> rcases inB with rfl | rfl | rfl
  · rfl
  · exact L.potential_sameShore h xy atA atB
  · exact L.potential_sameShore h zx.symm atA atB
  · exact L.potential_sameShore h xy.symm atA atB
  · rfl
  · exact L.potential_sameShore h yz atA atB
  · exact L.potential_sameShore h zx atA atB
  · exact L.potential_sameShore h yz.symm atA atB
  · rfl

structure LocalTrackPotential {q : L.Track e} (f : P.V → ZMod 2) where
  value : ∀ m : S.V, L.LocalVertex m → ZMod 2
  read : ∀ ⦃m : S.V⦄ ⦃x y : P.V⦄ (edge : P.complex.graph.Adj x y)
    (diff : tag (L.branch m) x ≠ tag (L.branch m) y),
    (∀ z, z = x ∨ z = y → L.SameShore e m z → value m (port P.complex (L.branch m) edge diff) = f z)

theorem exists_local_track_potential {q : L.Track e} {f : P.V → ZMod 2} (h : L.IsTrackPotential q f) :
    Nonempty (L.LocalTrackPotential (q := q) f) := by
  classical
  let sample (m : S.V) (x y : P.V) := if L.SameShore e m x then f x else f y
  have sample_read {m : S.V} {x y : P.V} (edge : P.complex.graph.Adj x y)
      (different : tag (L.branch m) x ≠ tag (L.branch m) y)
      (z : P.V) (ends : z = x ∨ z = y) (same : L.SameShore e m z) : sample m x y = f z := by
    rcases ends with rfl | rfl
    · simp [sample, same]
    · by_cases hX : L.SameShore e m x
      · simpa [sample, hX] using L.potential_sameShore h edge hX same
      · simp [sample, hX]
  let measure (m : S.V) (d : L.Direction m) (r : P.complex.Crossing (color (L.branch m) d)) :=
    sample m r.source r.target
  have accounted {m : S.V} {d : L.Direction m} (r : P.complex.Crossing (color (L.branch m) d)) :
      ∃ z, (z = r.source ∨ z = r.target) ∧ L.SameShore e m z ∧ measure m d r = f z := by
    rcases L.some_endpoint_sameShore e (L.crossing_tags r) with first | second
    · exact ⟨r.source, Or.inl rfl, first, sample_read r.edge (L.crossing_tags r) _ (Or.inl rfl) first⟩
    · exact ⟨r.target, Or.inr rfl, second, sample_read r.edge (L.crossing_tags r) _ (Or.inr rfl) second⟩
  have respects (m : S.V) (d : L.Direction m) (a b : P.complex.Crossing (color (L.branch m) d))
      (related : Relation.EqvGen (P.complex.CrossingStep (color (L.branch m) d)) a b) :
      measure m d a = measure m d b := by
    induction related with
    | rel a b one =>
      obtain ⟨x, inX, atX, valueX⟩ := accounted a
      obtain ⟨y, inY, atY, valueY⟩ := accounted b
      rw [valueX, valueY]
      cases one with
      | source common face =>
        exact L.potential_sameShore_in_face h face (inX.imp id Or.inl)
          (inY.imp (fun eq => eq.trans common.symm) Or.inr) atX atY
      | target common face =>
        rcases inX with hx | hx <;> rcases inY with hy | hy
        · exact L.potential_sameShore_in_face h face (Or.inr (Or.inl hx)) (Or.inr (Or.inr hy)) atX atY
        · exact L.potential_sameShore_in_face h face (Or.inr (Or.inl hx)) (Or.inl (hy.trans common.symm)) atX atY
        · exact L.potential_sameShore_in_face h face (Or.inl hx) (Or.inr (Or.inr hy)) atX atY
        · exact congrArg f (hx.trans (common.trans hy.symm))
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ first second => exact first.trans second
  let value (m : S.V) (v : L.LocalVertex m) : ZMod 2 :=
    match v with
    | .inl u => f u.val
    | .inr ⟨d, track⟩ =>
      let lifted : P.complex.Track (color (L.branch m) d) → ZMod 2 :=
        Quotient.lift (measure m d) (respects m d)
      lifted track
  refine ⟨⟨value, fun {m x y} edge diff z ends same => ?_⟩⟩
  cases br : L.branch m x with
  | none =>
    rw [port_of_none P.complex (L.branch m) edge diff br]
    change f x = f z
    rcases ends with rfl | rfl
    · rfl
    · exact L.potential_sameShore h edge (L.anchor_sameShore e br) same
  | some d =>
    rw [port_of_some P.complex (L.branch m) edge diff br]
    change sample m y x = f z
    exact sample_read edge.symm (Ne.symm diff) z ends.symm same

end WellNestedWordProblem.FiniteCyclicHierarchy.Placement

#print axioms WellNestedWordProblem.FiniteCyclicHierarchy.Placement.exists_local_track_potential
