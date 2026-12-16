import WNPlaneAxes

/-! One simultaneous sign-normalized generator for each selected
conjugacy class of directions. The commensurator is preserved. -/
namespace WNPlane.Axes
open MullerSchupp.ParentCosets (Related InfiniteOrder E)
open TreeAdjoiningLanguages.MonoidWordMarking (Marking)
open MullerSchupp.GrammarDifferences (read)
attribute [local instance] WNPlane.projectInstance
variable {G T J : Type} [Group G]

theorem same_stabilizer {a b : G} (rel : Related a b) (x : G) : E a x ↔ E b x := by
  constructor
  · intro h; exact MullerSchupp.ParentCosets.related_trans (MullerSchupp.ParentCosets.related_symm rel) (MullerSchupp.ParentCosets.related_trans h (push_related x rel))
  · intro h; exact MullerSchupp.ParentCosets.related_trans rel (MullerSchupp.ParentCosets.related_trans h (push_related x (MullerSchupp.ParentCosets.related_symm rel)))

theorem normalize {ev : T→G} (m : Marking ev) (wp : WellNestedMCFG.IsWellNestedMCFL {w | read ev w=1})
    (a : J→G) (live : ∀j,InfiniteOrder (a j)) (distinct : Distinct a) :
    ∃rho : J→G,(∀j,InfiniteOrder (rho j)) ∧ Distinct rho ∧ Rigid rho ∧
      (∀j,Related (rho j) (a j)) ∧ ∀j x,E (rho j) x↔E (a j) x := by
  classical
  choose n pos signed using fun j => normal_power_mathlib m wp (a j) (live j)
  let rho (j : J) := (a j)^(n j)
  have rel (j : J) : Related (rho j) (a j) := by
    change Related ((a j)^(n j)) (a j)
    rw [←natPow_project]
    exact WellNestedWordProblem.PowerRays.related_power (a j) (pos j)
  refine ⟨rho,?_,?_,?_,rel,fun j x => same_stabilizer (rel j) x⟩
  · intro j t ht h
    apply live j (n j*t) (Nat.mul_pos (pos j) ht)
    rw [natPow_project,pow_mul]
    exact (natPow_project _ _).symm.trans h
  · intro j k x h
    exact distinct _ _ _ (MullerSchupp.ParentCosets.related_trans (push_related x (MullerSchupp.ParentCosets.related_symm (rel j))) (MullerSchupp.ParentCosets.related_trans h (rel k)))
  · intro j x h
    have eq := signed j x ((same_stabilizer (rel j) x).mp h)
    apply (pair_iff _ _).mpr
    change MullerSchupp.ParentCosets.conj x (MullerSchupp.ParentCosets.pow (a j) (n j))=MullerSchupp.ParentCosets.pow (a j) (n j) ∨ MullerSchupp.ParentCosets.conj x (MullerSchupp.ParentCosets.pow (a j) (n j))=(MullerSchupp.ParentCosets.pow (a j) (n j))⁻¹ at eq
    rw [natPow_project] at eq
    exact eq

#print axioms normalize
end WNPlane.Axes
