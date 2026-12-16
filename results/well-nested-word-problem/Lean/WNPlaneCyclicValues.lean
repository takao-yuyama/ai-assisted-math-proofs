import WNPlaneBlueEvaluation
import WNCommensuratorSpines
import WNShortPowers

/-! A polynomial family taking all its values in a commensurator has
only one possible nonconstant character factor. This gives one cyclic
coset for its entire image, with the identity evaluation as the base. -/
namespace WNPlane.EvaluationProduct
open MullerSchupp.ParentCosets (InfiniteOrder Related)
open VirtualCentralizer ShortCoset WellNestedWordProblem.PathCoefficients.Families
open TreeAdjoiningLanguages.MonoidWordMarking (Marking)
open MullerSchupp.GrammarDifferences (read)
open WellNestedMCFG
attribute [local instance] WNPlane.projectInstance
variable {F G I T:Type} [Group F] [Group G]

theorem cyclic_values [Group.FG F] (tf:TorsionFiniteWP) {ev:T→G} (m:Marking ev)
    (wp:IsWellNestedMCFL {w | read ev w=1}) (A:Axes.System G) (f:I→F→*G) (prep:Adapted A f)
    (d:A.Dir) (p:F→G) (poly:p∈algebra (fun i x => f i x))
    (inside:∀x,p x∈commensuratorSubgroup (A.axis d)) :
    ∀x,p x*(p 1)⁻¹∈Subgroup.zpowers (A.axis d) := by
  obtain ⟨v,word⟩ := blue_word A f prep p poly
  exact CommensuratorSpines.relative_value tf m wp A (ofFamily A f prep) rfl d v p (p 1) word (inside 1) inside

theorem mem_iff_commute {ev:T→G} (m:Marking ev) (wp:IsWellNestedMCFL {w | read ev w=1})
    (A:Axes.System G) (d:A.Dir) (x:G) :
    x∈commensuratorSubgroup (A.axis d) ↔ Commute (A.axis d) (Axes.push x (A.axis d)) := by
  constructor
  · intro h
    obtain ⟨e,eq⟩ := A.transport x d
    have r : Related (A.axis d) (A.axis e) := MullerSchupp.ParentCosets.related_trans h (Axes.sign_related eq)
    obtain rfl := A.unique d e r
    rcases eq with eq|eq
    · rw [eq]
    · rw [eq]; exact (Commute.refl _).inv_right
  · intro h
    exact WellNestedWordProblem.ShortPowers.related_of_commute (no_plane m wp) _ _ (A.live d) (MullerSchupp.ParentCosets.infinite_conj x (A.live d)) h

def commutation (a:G) {J:Type} (p:WellNestedWordProblem.PathEquations.Expr G J) : WellNestedWordProblem.PathEquations.Expr G J :=
  let t := (p.mul (.const a)).mul p.inv
  (((WellNestedWordProblem.PathEquations.Expr.const a).mul t).mul (.const a⁻¹)).mul t.inv

theorem mem_test {ev:T→G} (m:Marking ev) (wp:IsWellNestedMCFL {w | read ev w=1})
    (A:Axes.System G) (d:A.Dir) {J:Type} (p:WellNestedWordProblem.PathEquations.Expr G J) (y:J→G) :
    p.eval y∈commensuratorSubgroup (A.axis d) ↔ (commutation (A.axis d) p).eval y=1 := by
  rw [mem_iff_commute m wp]
  let t := Axes.push (p.eval y) (A.axis d)
  change A.axis d*t=t*A.axis d ↔ A.axis d*t*(A.axis d)⁻¹*t⁻¹=1
  constructor
  · intro eq; rw [eq]; group
  · intro eq
    have e := congrArg (fun u => u*t*(A.axis d)) eq
    simpa [mul_assoc] using e

#print axioms cyclic_values
#print axioms mem_test
end WNPlane.EvaluationProduct
