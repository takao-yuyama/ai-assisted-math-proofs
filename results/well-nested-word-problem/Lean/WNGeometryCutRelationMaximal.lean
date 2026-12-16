import WNGeometryNoFixedFiniteCut
import WNGeometryCutOrientationHulls
import Mathlib.Order.Zorn
import Mathlib.Data.Setoid.Basic

/-! Finite generation removes the limit-ordinal obstruction in the
construction of a maximal invariant cut relation without fixed classes. -/
namespace WellNestedWordProblem.Geometry.RayBoundary
open Set

theorem chain_sup_rel {X : Type} {c : Set (Setoid X)}
    (line : IsChain (· ≤ ·) c) (nonempty : c.Nonempty) {x y : X} :
    (sSup c).r x y ↔ ∃ R ∈ c, R.r x y := by
  rw [Setoid.sSup_eq_eqvGen]
  constructor
  · intro hy
    induction hy with
    | rel x y h => exact h
    | refl x =>
      obtain ⟨R, rc⟩ := nonempty
      exact ⟨R, rc, R.refl x⟩
    | symm x y _ ih =>
      obtain ⟨R, rc, h⟩ := ih
      exact ⟨R, rc, R.symm h⟩
    | trans x y z _ _ first second =>
      obtain ⟨R, rc, hx⟩ := first
      obtain ⟨S, sc, hy⟩ := second
      rcases line.total rc sc with rs | sr
      · exact ⟨S, sc, S.trans (rs hx) hy⟩
      · exact ⟨R, rc, R.trans hx (sr hy)⟩
  · intro h
    exact Relation.EqvGen.rel _ _ h

/-- If no relation in a chain has a class fixed by all generators,
their supremum has no such class. Invariance is inherited as well. -/
theorem lift_chain_no_fixed {G X T : Type} (act : G → X → X) (ev : T → G)
    (alphabet : List T) (all : ∀ t, t ∈ alphabet)
    {c : Set (Setoid X)} (line : IsChain (· ≤ ·) c) (nonempty : c.Nonempty)
    (avoid : ∀ R ∈ c, (∀ g x y, R.r x y → R.r (act g x) (act g y)) ∧
      ∀ x, ∃ t, ¬ R.r x (act (ev t) x)) :
    (∀ g x y, (sSup c).r x y → (sSup c).r (act g x) (act g y)) ∧
      ∀ x, ∃ t, ¬ (sSup c).r x (act (ev t) x) := by
  classical
  refine ⟨fun g x y h => ?_, fun x => ?_⟩
  · obtain ⟨R, rc, related⟩ := (chain_sup_rel line nonempty).mp h
    exact (le_sSup rc) ((avoid R rc).1 g x y related)
  by_contra fixed
  push Not at fixed
  have bounded (L : List T) : ∃ R ∈ c, ∀ t ∈ L, R.r x (act (ev t) x) := by
    induction L with
    | nil =>
      obtain ⟨R, rc⟩ := nonempty
      exact ⟨R, rc, by simp⟩
    | cons t L ih =>
      obtain ⟨R, rc, hr⟩ := ih
      obtain ⟨S, sc, hs⟩ := (chain_sup_rel line nonempty).mp (fixed t)
      rcases line.total rc sc with rs | sr
      · exact ⟨S, sc, fun u hu => (List.mem_cons.mp hu).elim (fun e => e.symm ▸ hs)
          (fun h => rs (hr u h))⟩
      · exact ⟨R, rc, fun u hu => (List.mem_cons.mp hu).elim (fun e => e.symm ▸ sr hs) (hr u)⟩
  obtain ⟨R, rc, hr⟩ := bounded alphabet
  obtain ⟨t, nt⟩ := (avoid R rc).2 x
  exact nt (hr t (all t))

/-- Convexity for the betweenness relation given by actual singleton
cuts of the continuum. -/
def CutConvex {X : Type} [TopologicalSpace X] (R : Setoid X) : Prop :=
  ∀ ⦃x y z⦄, R.r x y → z ∈ singletonSeparators x y → R.r x z

theorem separators_of_subinterval {X : Type} [TopologicalSpace X] [ConnectedSpace X]
    {x y z : X} (between : z ∈ singletonSeparators x y) :
    singletonSeparators x z ⊆ singletonSeparators x y := by
  obtain ⟨A, ax, ay⟩ := between
  rintro p ⟨B, bx, bz⟩
  have zA : z ∈ A.left ∩ A.right := A.seam ▸ mem_singleton _
  have pB : p ∈ B.left ∩ B.right := B.seam ▸ mem_singleton _
  have xA : x ∈ A.left :=
    (show x ∈ A.left ∪ A.right from A.cover ▸ mem_univ _).resolve_right ax
  have xB : x ∈ B.left :=
    (show x ∈ B.left ∪ B.right from B.cover ▸ mem_univ _).resolve_right bx
  have zB : z ∈ B.right :=
    (show z ∈ B.left ∪ B.right from B.cover ▸ mem_univ _).resolve_left bz
  have yA : y ∈ A.right :=
    (show y ∈ A.left ∪ A.right from A.cover ▸ mem_univ _).resolve_left ay
  have pA : p ∈ A.left := by
    by_contra away
    exact bz (B.side_subset_of_avoiding A.left
      (connected_singleton_side A.left A.right z A.leftClosed A.rightClosed A.cover A.seam)
      away ⟨x, xA, xB⟩ zA.1)
  have away : p ∉ A.right := by
    intro right
    have eq : p = z := show p ∈ ({z} : Set X) from A.seam ▸ (show p ∈ A.left ∩ A.right from ⟨pA, right⟩)
    exact bz (eq ▸ pB.1)
  have yB : y ∈ B.right := B.swap.side_subset_of_avoiding A.right
    (connected_singleton_side A.right A.left z A.rightClosed A.leftClosed
      ((union_comm ..).trans A.cover) ((inter_comm ..).trans A.seam))
    away ⟨z, zA.2, zB⟩ yA
  exact ⟨B, bx, fun left => away ((show y = p from
    (show y ∈ ({p} : Set X) from B.seam ▸ (show y ∈ B.left ∩ B.right from ⟨left, yB⟩))) ▸ yA)⟩

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
attribute [local instance] Electric.Combing.toGroup
variable {G T : Type} [GroupLaw G] {ev : T → G} [Infinite G]
variable (m : Marking ev) (C : ℕ) (hyp : Rips.FourPoint (wordDistance m) C)
local notation "Y" => Boundary (wordDistance m) (1 : G)
local notation "β" => boundaryAction m C hyp

/-- Between the finite-cut relation and the rational-cut relation, a
hypothetical global cut gives a maximal invariant convex relation with
no class fixed by all generators. -/
theorem maximal_cut_relation (ends : OneEnded ev)
    (wp : WellNestedMCFG.IsWellNestedMCFL {w | MullerSchupp.GrammarDifferences.read ev w = 1})
    (tf : ∀ g : G, IsOfFinOrder g → g = 1) (p : Y)
    (cut : ¬ IsPreconnected ({p} : Set Y)ᶜ) :
    letI := connected_boundary m C hyp ends
    ∃ R : Setoid Y, finiteCutSetoid Y ≤ R ∧ R ≤ rationalCutSetoid Y ∧ CutConvex R ∧
      (∀ g x y, R.r x y → R.r (β g x) (β g y)) ∧
      (∀ x, ∃ t : T, ¬ R.r x (β (ev t) x)) ∧
      ∀ S : Setoid Y, R ≤ S → S ≤ rationalCutSetoid Y → CutConvex S →
        (∀ g x y, S.r x y → S.r (β g x) (β g y)) →
        (∀ x, ∃ t : T, ¬ S.r x (β (ev t) x)) → S = R := by
  let _ : ConnectedSpace Y := connected_boundary m C hyp ends
  let good : Set (Setoid Y) := {R | finiteCutSetoid Y ≤ R ∧ R ≤ rationalCutSetoid Y ∧ CutConvex R ∧
    (∀ g x y, R.r x y → R.r (β g x) (β g y)) ∧ ∀ x, ∃ t, ¬ R.r x (β (ev t) x)}
  have base : finiteCutSetoid Y ∈ good := by
    refine ⟨le_rfl, ?_, ?_, ?_, ?_⟩
    · intro x y h
      exact finite_implies_rational h
    · intro x y z h mid
      exact (show (singletonSeparators x y).Finite from h).subset (separators_of_subinterval mid)
    · intro g x y h
      change (singletonSeparators (β g x) (β g y)).Finite
      rw [← singletonSeparators_map]
      exact (show (singletonSeparators x y).Finite from h).image _
    · intro x
      obtain ⟨s, many⟩ := generator_infinite_separators m C hyp ends wp tf p cut x
      exact ⟨s, many⟩
  have bound (c : Set (Setoid Y)) (sub : c ⊆ good) (line : IsChain (· ≤ ·) c)
      (r : Setoid Y) (rc : r ∈ c) : ∃ ub ∈ good, ∀ S ∈ c, S ≤ ub := by
    have convex : CutConvex (sSup c) := by
      intro x y z related mid
      obtain ⟨S, sc, h⟩ := (chain_sup_rel line ⟨r, rc⟩).mp related
      exact (le_sSup sc) ((sub sc).2.2.1 h mid)
    have upper : sSup c ∈ good := ⟨(sub rc).1.trans (le_sSup rc),
      sSup_le (fun S sc => (sub sc).2.1), convex,
      lift_chain_no_fixed (fun g x => β g x) ev m.letters m.all line ⟨r, rc⟩
        (fun R mem => (sub mem).2.2.2)⟩
    exact ⟨sSup c, upper, fun S sc => le_sSup sc⟩
  obtain ⟨R, _, hg, max⟩ := zorn_le_nonempty₀ good bound _ base
  exact ⟨R, hg.1, hg.2.1, hg.2.2.1, hg.2.2.2.1, hg.2.2.2.2,
    fun S larger below convex sym no => le_antisymm
      (max (show S ∈ good from ⟨hg.1.trans larger, below, convex, sym, no⟩) larger) larger⟩

#print axioms separators_of_subinterval
#print axioms lift_chain_no_fixed
#print axioms maximal_cut_relation
end WellNestedWordProblem.Geometry.RayBoundary
