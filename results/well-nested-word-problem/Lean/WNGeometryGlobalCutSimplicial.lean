import WNGeometryCutPretreeDerived
import WNGeometryStableCutRelation

/-! The extremal cut relation can be required to have convex classes in the
actual completed pretree. Thus a fixed class of a finite-interval successor
gives a simplicial tree on the quotient classes. -/
namespace WellNestedWordProblem.Geometry.RayBoundary.CutTree

open Set WellNestedWordProblem.Pretree
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
attribute [local instance] Electric.Combing.toGroup

variable {G T : Type} [GroupLaw G] [Infinite G] {ev : T → G}
variable (m : Marking ev) (C : ℕ) (hyp : Rips.FourPoint (wordDistance m) C)

local notation "Y" => Boundary (wordDistance m) (1 : G)
local notation "β" => boundaryAction m C hyp

theorem maximal_full_cut_relation (ends : OneEnded ev)
    (wp : WellNestedMCFG.IsWellNestedMCFL {w | MullerSchupp.GrammarDifferences.read ev w = 1})
    (tf : ∀ g : G, IsOfFinOrder g → g = 1) (p : Y)
    (cut : ¬ IsPreconnected ({p} : Set Y)ᶜ) :
    letI := connected_boundary m C hyp ends
    letI := compact_boundary m C hyp
    ∃ (R : Setoid Y) (above : finiteCutSetoid Y ≤ R), R ≤ rationalCutSetoid Y ∧
      (pretree (X := Y)).Full (lifted R above) ∧
      (∀ g x y, R.r x y → R.r (β g x) (β g y)) ∧
      (∀ x, ∃ t : T, ¬ R.r x (β (ev t) x)) ∧
      ∀ (S : Setoid Y) (more : R ≤ S), S ≤ rationalCutSetoid Y →
        (pretree (X := Y)).Full (lifted S (above.trans more)) →
        (∀ g x y, S.r x y → S.r (β g x) (β g y)) →
        (∀ x, ∃ t : T, ¬ S.r x (β (ev t) x)) → S = R := by
  let _ : ConnectedSpace Y := connected_boundary m C hyp ends
  let _ : CompactSpace Y := compact_boundary m C hyp
  let good : Set (Setoid Y) := {R | ∃ above : finiteCutSetoid Y ≤ R,
    R ≤ rationalCutSetoid Y ∧ (pretree (X := Y)).Full (lifted R above) ∧
      (∀ g x y, R.r x y → R.r (β g x) (β g y)) ∧
      (∀ x, ∃ t : T, ¬ R.r x (β (ev t) x))}
  have base : finiteCutSetoid Y ∈ good := by
    refine ⟨le_rfl, ?_, finite_cut_lift_full, ?_, ?_⟩
    · intro x y finite
      exact finite_implies_rational finite
    · intro g x y hx
      change (singletonSeparators (β g x) (β g y)).Finite
      rw [← singletonSeparators_map]
      exact (show (singletonSeparators x y).Finite from hx).image _
    · intro x
      exact generator_infinite_separators m C hyp ends wp tf p cut x
  have upper (c : Set (Setoid Y)) (inc : c ⊆ good) (line : IsChain (· ≤ ·) c)
      (r : Setoid Y) (rc : r ∈ c) : ∃ S ∈ good, ∀ s ∈ c, s ≤ S := by
    have above : finiteCutSetoid Y ≤ sSup c := (inc rc).choose.trans (le_sSup rc)
    have below : sSup c ≤ rationalCutSetoid Y := sSup_le (fun _ h => (inc h).choose_spec.1)
    have full : (pretree (X := Y)).Full (lifted (sSup c) above) := by
      intro u v w related middle
      obtain ⟨x, y, ux, vy, xy⟩ := related
      obtain ⟨s, sc, xy⟩ := (chain_sup_rel line ⟨r, rc⟩).mp xy
      obtain ⟨hs, _, convex, _, _⟩ := inc sc
      obtain ⟨a, b, ua, wb, ab⟩ := convex (show (lifted s hs).r u v from ⟨x, y, ux, vy, xy⟩) middle
      exact ⟨a, b, ua, wb, (le_sSup sc) ab⟩
    have action := lift_chain_no_fixed (fun g x => β g x) ev m.letters m.all line ⟨r, rc⟩
      (fun _ h => (inc h).choose_spec.2.2)
    exact ⟨sSup c, ⟨above, below, full, action⟩, fun s sc => le_sSup sc⟩
  obtain ⟨R, _, hR, max⟩ := zorn_le_nonempty₀ good upper _ base
  obtain ⟨above, below, full, equiv, free⟩ := hR
  refine ⟨R, above, below, full, equiv, free, ?_⟩
  intro S more low convex act avoid
  exact le_antisymm (max (show S ∈ good from ⟨above.trans more, low, convex, act, avoid⟩) more) more

/-- A hypothetical global cut yields a nontrivial rational quotient or an
actual simplicial tree on the finite-interval component of its next cut
relation. The component is specified by a generator-fixed class. -/
theorem global_cut_simplicial_alternative (ends : OneEnded ev)
    (wp : WellNestedMCFG.IsWellNestedMCFL {w | MullerSchupp.GrammarDifferences.read ev w = 1})
    (tf : ∀ g : G, IsOfFinOrder g → g = 1) (p : Y)
    (cut : ¬ IsPreconnected ({p} : Set Y)ᶜ) :
    letI := connected_boundary m C hyp ends
    letI := compact_boundary m C hyp
    Nontrivial (RationalQuot Y) ∨
      ∃ (R : Setoid Y) (above : finiteCutSetoid Y ≤ R)
        (full : (pretree (X := Y)).Full (lifted R above)),
        R ≤ rationalCutSetoid Y ∧ (∀ g x y, R.r x y → R.r (β g x) (β g y)) ∧
        (∀ x, ∃ t : T, ¬ R.r x (β (ev t) x)) ∧
        ∃ x : Y, (∀ t : T, (finiteCutSuccessor R).r x (β (ev t) x)) ∧
          let Q := (pretree (X := Y)).quotient (lifted R above) full
          (Q.graph.induce {v | (Q.interval (Quotient.mk (lifted R above) (boundaryPoint x)) v).Finite}).IsTree := by
  classical
  let _ : ConnectedSpace Y := connected_boundary m C hyp ends
  let _ : CompactSpace Y := compact_boundary m C hyp
  obtain ⟨R, above, below, full, equiv, free, max⟩ := maximal_full_cut_relation m C hyp ends wp tf p cut
  have convex := lifted_between_centers R above full
  have step := le_finiteCutSuccessor R convex
  by_cases survives : ∀ x, ∃ t : T, ¬ (finiteCutSuccessor R).r x (β (ev t) x)
  · have same := max (finiteCutSuccessor R) step (finiteCutSuccessor_le_rational R below)
      (successor_lift_full R above full (above.trans step))
      (fun g _ _ related => finiteCutSuccessor_equivariant R (β g) (equiv g _ _) related)
      survives
    have eq := stable_cut_relation_eq_rational R convex below same
    obtain ⟨t, apart⟩ := free p
    rw [eq] at apart
    exact Or.inl ⟨rationalProjection p, rationalProjection (β (ev t) p),
      fun same => apart (Quotient.exact same)⟩
  · push Not at survives
    obtain ⟨x, fixed⟩ := survives
    exact Or.inr ⟨R, above, full, below, equiv, free, x, fixed,
      (pretree (X := Y)).discrete_quotient_class_isTree _ full (boundaryPoint x)⟩

#print axioms maximal_full_cut_relation
#print axioms global_cut_simplicial_alternative

end WellNestedWordProblem.Geometry.RayBoundary.CutTree
