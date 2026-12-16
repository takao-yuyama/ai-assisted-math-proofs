import WellNestedWordProblem.FiniteCyclicHierarchy.Complex

/-! Intersection with the two sides of an edge of the target tree.
Crossing edges of the complex are joined through triangles. The indicator
of each such connected component is a closed binary cochain. -/

namespace WellNestedWordProblem.FiniteCyclicHierarchy.Complex

variable {V : Type} (X : Complex V) (color : V → Bool)

/-- Orient each crossing from the false side to the true side. -/
@[ext] structure Crossing where
  source : V
  target : V
  edge : X.graph.Adj source target
  from_false : color source = false
  to_true : color target = true

inductive CrossingStep : X.Crossing color → X.Crossing color → Prop
  | source (a b : X.Crossing color) (common : a.source = b.source)
      (triangle : X.face a.source a.target b.target) : CrossingStep a b
  | target (a b : X.Crossing color) (common : a.target = b.target)
      (triangle : X.face a.target a.source b.source) : CrossingStep a b

def trackSetoid : Setoid (X.Crossing color) := Relation.EqvGen.setoid (X.CrossingStep color)

abbrev Track := Quotient (X.trackSetoid color)

def track (e : X.Crossing color) : X.Track color := Quotient.mk _ e

private def hits (A : X.Track color) (x y : V) : Prop :=
  ∃ e : X.Crossing color, X.track color e = A ∧
    ((e.source = x ∧ e.target = y) ∨ (e.source = y ∧ e.target = x))

noncomputable def trackCochain (A : X.Track color) : Cochain V := by
  classical
  exact
    { value := fun x y => if X.hits color A x y then 1 else 0
      symm := fun x y => by
        have equiv : X.hits color A x y ↔ X.hits color A y x :=
          ⟨fun ⟨e, part, ends⟩ => ⟨e, part, ends.symm⟩, fun ⟨e, part, ends⟩ => ⟨e, part, ends.symm⟩⟩
        simp only [equiv]
      diag := fun x => by
        have miss : ¬ X.hits color A x x := by
          rintro ⟨e, _, ⟨l, r⟩ | ⟨l, r⟩⟩ <;>
            exact Bool.false_ne_true ((l ▸ e.from_false).symm.trans (r ▸ e.to_true))
        simp [miss] }

theorem trackCochain_of_same_side (A : X.Track color) {x y : V} (same : color x = color y) :
    (X.trackCochain color A).value x y = 0 := by
  classical
  have miss : ¬ X.hits color A x y := by
    rintro ⟨e, _, ⟨l, r⟩ | ⟨l, r⟩⟩
    · exact Bool.false_ne_true ((l ▸ e.from_false).symm.trans (same.trans (r ▸ e.to_true)))
    · exact Bool.false_ne_true ((l ▸ e.from_false).symm.trans (same.symm.trans (r ▸ e.to_true)))
  simp [trackCochain, miss]

open Classical in
theorem trackCochain_on_crossing (A : X.Track color) (e : X.Crossing color) :
    (X.trackCochain color A).value e.source e.target =
      if X.track color e = A then 1 else 0 := by
  classical
  have hit : X.hits color A e.source e.target ↔ X.track color e = A := by
    constructor
    · rintro ⟨f, part, ⟨l, r⟩ | ⟨l, r⟩⟩
      · rwa [show f = e from Crossing.ext l r] at part
      · exact (Bool.false_ne_true ((l ▸ f.from_false).symm.trans e.to_true)).elim
    · exact fun h => ⟨e, h, Or.inl ⟨rfl, rfl⟩⟩
  simp [trackCochain, hit]

private theorem trackCochain_on_two_sides (A : X.Track color) {x y z : V}
    (tri : X.face x y z) (across : color x ≠ color y) (same : color y = color z) :
    (X.trackCochain color A).value x y = (X.trackCochain color A).value x z := by
  classical
  let w := X.trackCochain color A
  have xz := (X.side (X.rotate (X.rotate tri))).symm
  cases hx : color x
  · have hy : color y = true := Bool.eq_true_of_ne_false (fun he => across (hx.trans he.symm))
    let a : X.Crossing color := ⟨x, y, X.side tri, hx, hy⟩
    let b : X.Crossing color := ⟨x, z, xz, hx, same.symm.trans hy⟩
    have eq : X.track color a = X.track color b :=
      Quotient.sound (.rel _ _ (.source a b rfl tri))
    change w.value a.source a.target = w.value b.source b.target
    simp only [w, trackCochain_on_crossing, eq]
  · have hy : color y = false := Bool.eq_false_of_ne_true (fun he => across (hx.trans he.symm))
    let a : X.Crossing color := ⟨y, x, (X.side tri).symm, hy, hx⟩
    let b : X.Crossing color := ⟨z, x, xz.symm, same.symm.trans hy, hx⟩
    have eq : X.track color a = X.track color b :=
      Quotient.sound (.rel _ _ (.target a b rfl tri))
    rw [w.symm x y, w.symm x z]
    change w.value a.source a.target = w.value b.source b.target
    simp only [w, trackCochain_on_crossing, eq]

theorem trackCochain_closed (A : X.Track color) : X.Closed (X.trackCochain color A) := by
  intro x y z tri
  let w := X.trackCochain color A
  by_cases xy : color x = color y
  · rw [trackCochain_of_same_side X color A xy, zero_add]
    by_cases yz : color y = color z
    · rw [trackCochain_of_same_side X color A yz, trackCochain_of_same_side X color A (xy.trans yz)]
    · have eq := trackCochain_on_two_sides X color A (X.rotate (X.rotate tri)) (Ne.symm (fun h => yz (xy.symm.trans h))) xy
      exact (w.symm y z).trans (eq.symm.trans (w.symm z x))
  · by_cases yz : color y = color z
    · rw [trackCochain_of_same_side X color A yz, add_zero]
      exact trackCochain_on_two_sides X color A tri xy yz
    · have same : color x = color z := by
        cases h₁ : color x <;> cases h₂ : color y <;> cases h₃ : color z <;> simp_all
      have eq := trackCochain_on_two_sides X color A (X.swap tri) (Ne.symm xy) same
      rw [trackCochain_of_same_side X color A same, w.symm x y, eq, add_self_modTwo]

/-- The potential for a track indicator changes precisely on that track. -/
theorem exists_track_potential (exactness : X.Exact) (A : X.Track color) :
    ∃ f : V → ZMod 2, ∀ ⦃x y⦄, X.graph.Adj x y → f x + f y = (X.trackCochain color A).value x y :=
  exactness _ (trackCochain_closed X color A)

end WellNestedWordProblem.FiniteCyclicHierarchy.Complex

#print axioms WellNestedWordProblem.FiniteCyclicHierarchy.Complex.exists_track_potential
