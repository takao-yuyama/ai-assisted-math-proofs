import WellNestedWordProblem.RelativeSurfaceMaps.UnfoldDartSides
import Mathlib.Logic.Equiv.Sum

/-! Reverse one fold by splitting one open class and its reversed closed class. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.EssentialFold

open SimpleGraph WellNestedWordProblem.GraphPair.Whitehead WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Spanning

variable {I E : Type} {w : Multiword I E} {H : PeripheralGraph w}
variable (F : EssentialFold H) (sep : F.vertices.SeparatesVisits (G := H))

variable (A : Origami (F.foldedGraph sep)) (essential : A.Essential)

noncomputable abbrev reverseClass : A.Open := A.openClass (F.reverseImage sep)

theorem forwardClass_ne_reverse : A.openClass (F.forwardImage sep) ≠ F.reverseClass sep A := by
  intro eq
  have sign : F.first.2 = !F.first.2 :=
    congrArg (fun d : WellNestedWordProblem.GraphPair.Direction E => d.2) (A.open_label (Quotient.exact eq))
  cases h : F.first.2 <;> simp [h] at sign

noncomputable abbrev UnfoldKey := {c : A.Open // c ≠ F.reverseClass sep A} ⊕ Bool

noncomputable def collapseKey : F.UnfoldKey sep A → A.Open :=
  Sum.elim Subtype.val (fun _ => F.reverseClass sep A)

noncomputable def unfoldKey (d : Lit H.E') : F.UnfoldKey sep A := by
  classical
  exact if same : A.openClass ((F.foldProjection sep).dartMap d) = F.reverseClass sep A then
    .inr (F.dartSide sep A essential d same)
  else .inl ⟨A.openClass ((F.foldProjection sep).dartMap d), same⟩

theorem unfoldKey_of_split (d : Lit H.E')
    (same : A.openClass ((F.foldProjection sep).dartMap d) = F.reverseClass sep A) :
    F.unfoldKey sep A essential d = .inr (F.dartSide sep A essential d same) := by
  classical
  simp only [unfoldKey, dite_eq_left same]

theorem unfoldKey_of_unsplit (d : Lit H.E')
    (other : A.openClass ((F.foldProjection sep).dartMap d) ≠ F.reverseClass sep A) :
    F.unfoldKey sep A essential d = .inl ⟨A.openClass ((F.foldProjection sep).dartMap d), other⟩ := by
  classical
  simp only [unfoldKey, dite_eq_right other]

theorem collapse_unfoldKey (d : Lit H.E') :
    F.collapseKey sep A (F.unfoldKey sep A essential d) = A.openClass ((F.foldProjection sep).dartMap d) := by
  by_cases same : A.openClass ((F.foldProjection sep).dartMap d) = F.reverseClass sep A
  · rw [F.unfoldKey_of_split sep A essential d same]
    exact same.symm
  · rw [F.unfoldKey_of_unsplit sep A essential d same]
    rfl

theorem unfoldKey_reverse_first :
    F.unfoldKey sep A essential (flip F.first) = .inr false :=
  (F.unfoldKey_of_split sep A essential _ rfl).trans
    (congrArg Sum.inr (F.dartSide_reverse_first sep A essential))

theorem unfoldKey_reverse_second :
    F.unfoldKey sep A essential (flip F.second) = .inr true :=
  (F.unfoldKey_of_split sep A essential _ (congrArg A.openClass (F.folded_reverse_second sep))).trans
    (congrArg Sum.inr (F.dartSide_reverse_second sep A essential))

theorem unfoldKey_surjective : Function.Surjective (F.unfoldKey sep A essential) := by
  rintro (⟨c, other⟩ | b)
  · obtain ⟨d, rfl⟩ := A.openClass_surjective c
    obtain ⟨e, rfl⟩ := F.folded_darts_surjective sep d
    exact ⟨e, F.unfoldKey_of_unsplit sep A essential e other⟩
  · cases b
    · exact ⟨flip F.first, F.unfoldKey_reverse_first sep A essential⟩
    · exact ⟨flip F.second, F.unfoldKey_reverse_second sep A essential⟩

/-- The open classes of the lift are unchanged away from the reverse
class. The two routes at that class determine its two new classes. -/
noncomputable def unfolded : Origami H where
  openSetoid := Setoid.ker (F.unfoldKey sep A essential)
  open_label := by
    intro d e same
    have image := congrArg (F.collapseKey sep A)
      (show F.unfoldKey sep A essential d = F.unfoldKey sep A essential e from same)
    rw [F.collapse_unfoldKey, F.collapse_unfoldKey] at image
    exact (F.dartLabel_image sep d).symm.trans
      ((A.open_label (Quotient.exact image)).trans (F.dartLabel_image sep e))

theorem unfolded_rel_iff (d e : Lit H.E') :
    (F.unfolded sep A essential).openSetoid.r d e ↔ F.unfoldKey sep A essential d = F.unfoldKey sep A essential e := Iff.rfl

noncomputable def unfoldedOpenKeys : (F.unfolded sep A essential).Open ≃ F.UnfoldKey sep A := by
  let code : (F.unfolded sep A essential).Open → F.UnfoldKey sep A :=
    Quotient.lift (F.unfoldKey sep A essential) fun _ _ same => same
  refine Equiv.ofBijective code ⟨?_, ?_⟩
  · intro c d eq
    obtain ⟨a, rfl⟩ := (F.unfolded sep A essential).openClass_surjective c
    obtain ⟨b, rfl⟩ := (F.unfolded sep A essential).openClass_surjective d
    exact Quotient.sound ((F.unfolded_rel_iff sep A essential a b).mpr eq)
  · intro c
    obtain ⟨a, eq⟩ := F.unfoldKey_surjective sep A essential c
    exact ⟨(F.unfolded sep A essential).openClass a, eq⟩

@[simp] theorem unfoldedOpenKeys_mk (d : Lit H.E') :
    F.unfoldedOpenKeys sep A essential ((F.unfolded sep A essential).openClass d) = F.unfoldKey sep A essential d := rfl

noncomputable def unfoldedOpenMap : (F.unfolded sep A essential).Open → A.Open :=
  F.collapseKey sep A ∘ F.unfoldedOpenKeys sep A essential

@[simp] theorem unfoldedOpenMap_mk (d : Lit H.E') :
    F.unfoldedOpenMap sep A essential ((F.unfolded sep A essential).openClass d) = A.openClass ((F.foldProjection sep).dartMap d) :=
  F.collapse_unfoldKey sep A essential d

theorem unfoldedOpenMap_surjective : Function.Surjective (F.unfoldedOpenMap sep A essential) := by
  intro c
  obtain ⟨d, rfl⟩ := A.openClass_surjective c
  obtain ⟨e, rfl⟩ := F.folded_darts_surjective sep d
  exact ⟨(F.unfolded sep A essential).openClass e, F.unfoldedOpenMap_mk sep A essential e⟩

theorem unfolded_open_forward : (F.unfolded sep A essential).openClass F.first = (F.unfolded sep A essential).openClass F.second := by
  apply (F.unfoldedOpenKeys sep A essential).injective
  have image := congrArg A.openClass (F.folded_forward_second sep)
  have other := F.forwardClass_ne_reverse sep A
  rw [F.unfoldedOpenKeys_mk, F.unfoldedOpenKeys_mk,
    F.unfoldKey_of_unsplit sep A essential F.first other,
    F.unfoldKey_of_unsplit sep A essential F.second (fun h => other (image.symm.trans h))]
  exact congrArg Sum.inl (Subtype.ext image.symm)

theorem unfolded_closed_reverse : (F.unfolded sep A essential).closedClass (flip F.first) = (F.unfolded sep A essential).closedClass (flip F.second) :=
  by
    simpa only [Origami.openClosed_mk] using
      congrArg (F.unfolded sep A essential).openClosed (F.unfolded_open_forward sep A essential)

private theorem split_class_eq (b : Bool) {c : (F.unfolded sep A essential).Open}
    (eq : F.unfoldedOpenKeys sep A essential c = .inr b) :
    c = (F.unfolded sep A essential).openClass (if b then flip F.second else flip F.first) := by
  apply (F.unfoldedOpenKeys sep A essential).injective
  cases b
  · exact eq.trans (F.unfoldKey_reverse_first sep A essential).symm
  · exact eq.trans (F.unfoldKey_reverse_second sep A essential).symm

theorem unfoldedOpenMap_cases {c d : (F.unfolded sep A essential).Open}
    (image : F.unfoldedOpenMap sep A essential c = F.unfoldedOpenMap sep A essential d) :
    c = d ∨ (c = (F.unfolded sep A essential).openClass (flip F.first) ∧ d = (F.unfolded sep A essential).openClass (flip F.second)) ∨
      (c = (F.unfolded sep A essential).openClass (flip F.second) ∧ d = (F.unfolded sep A essential).openClass (flip F.first)) := by
  let equiv := F.unfoldedOpenKeys sep A essential
  change F.collapseKey sep A (equiv c) = F.collapseKey sep A (equiv d) at image
  rcases hc : equiv c with x | i <;> rcases hd : equiv d with y | j <;> rw [hc, hd] at image
  · exact Or.inl (equiv.injective (hc.trans ((congrArg Sum.inl (Subtype.ext image)).trans hd.symm)))
  · exact (x.property image).elim
  · exact (y.property image.symm).elim
  · cases i <;> cases j
    · exact Or.inl (equiv.injective (hc.trans hd.symm))
    · exact Or.inr (Or.inl ⟨F.split_class_eq sep A essential false hc,
        F.split_class_eq sep A essential true hd⟩)
    · exact Or.inr (Or.inr ⟨F.split_class_eq sep A essential true hc,
        F.split_class_eq sep A essential false hd⟩)
    · exact Or.inl (equiv.injective (hc.trans hd.symm))

noncomputable def unfoldedClosedMap : (F.unfolded sep A essential).Closed → A.Closed :=
  A.openClosed ∘ F.unfoldedOpenMap sep A essential ∘ (F.unfolded sep A essential).openClosed.symm

@[simp] theorem unfoldedClosedMap_mk (d : Lit H.E') :
    F.unfoldedClosedMap sep A essential ((F.unfolded sep A essential).closedClass d) = A.closedClass ((F.foldProjection sep).dartMap d) := by
  simp only [unfoldedClosedMap, Function.comp_apply, Origami.openClosed_symm_mk, unfoldedOpenMap_mk,
    Projection.dartMap_flip, Origami.openClosed_mk, flip_twice]

theorem unfoldedClosedMap_surjective : Function.Surjective (F.unfoldedClosedMap sep A essential) :=
  A.openClosed.surjective.comp ((F.unfoldedOpenMap_surjective sep A essential).comp
    (F.unfolded sep A essential).openClosed.symm.surjective)

theorem unfoldedClosedMap_cases {c d : (F.unfolded sep A essential).Closed}
    (image : F.unfoldedClosedMap sep A essential c = F.unfoldedClosedMap sep A essential d) :
    c = d ∨ (c = (F.unfolded sep A essential).closedClass F.first ∧ d = (F.unfolded sep A essential).closedClass F.second) ∨
      (c = (F.unfolded sep A essential).closedClass F.second ∧ d = (F.unfolded sep A essential).closedClass F.first) := by
  have same := A.openClosed.injective image
  let U := F.unfolded sep A essential
  have turn {c : U.Closed} {a : Lit H.E'} (eq : U.openClosed.symm c = U.openClass (flip a)) :
      c = U.closedClass a := by
    simpa only [Origami.openClosed_mk, flip_twice, Equiv.apply_symm_apply] using congrArg U.openClosed eq
  rcases F.unfoldedOpenMap_cases sep A essential same with h | ⟨hc, hd⟩ | ⟨hc, hd⟩
  · exact Or.inl ((F.unfolded sep A essential).openClosed.symm.injective h)
  · exact Or.inr (Or.inl ⟨turn hc, turn hd⟩)
  · exact Or.inr (Or.inr ⟨turn hc, turn hd⟩)

theorem card_unfolded_open : Nat.card (F.unfolded sep A essential).Open = Nat.card A.Open + 1 := by
  classical
  let single : {c : A.Open // ¬ c ≠ F.reverseClass sep A} ≃ Unit := {
    toFun := fun _ => ()
    invFun := fun _ => ⟨F.reverseClass sep A, not_not_intro rfl⟩
    left_inv := fun c => Subtype.ext (not_not.mp c.property).symm
    right_inv := fun c => by cases c; rfl
  }
  have split := Nat.card_congr (Equiv.sumCompl (fun c : A.Open => c ≠ F.reverseClass sep A))
  rw [Nat.card_sum, Nat.card_congr single, Nat.card_unique (α := Unit)] at split
  rw [Nat.card_congr (F.unfoldedOpenKeys sep A essential)]
  change Nat.card (_ ⊕ Bool) = _
  rw [Nat.card_sum, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]
  omega

theorem card_unfolded_closed : Nat.card (F.unfolded sep A essential).Closed = Nat.card A.Closed + 1 := by
  rw [← Nat.card_congr (F.unfolded sep A essential).openClosed, F.card_unfolded_open, Nat.card_congr A.openClosed]

end WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.EssentialFold

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.EssentialFold.unfolded
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.EssentialFold.unfoldedClosedMap_cases
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.EssentialFold.card_unfolded_open
