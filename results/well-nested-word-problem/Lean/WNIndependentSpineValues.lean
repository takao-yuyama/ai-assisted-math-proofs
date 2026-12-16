import WNPlaneCyclicValues
import WNExchangeTorsionFinite

/-! The red and blue spines may be interpolated independently. For a
fixed expression in their joint coefficients, membership in a given
commensurator extends to both equational closures. Its value differs
from the joint reference value by a power on one fixed axis. -/
namespace WNPlane.CommensuratorSpines
open WellNestedWordProblem.PathEquations WellNestedWordProblem.PathCoefficients.Families
open EvaluationProduct VirtualCentralizer ShortCoset
open TreeAdjoiningLanguages.MonoidWordMarking (Marking)
open MullerSchupp.GrammarDifferences (read)
attribute [local instance] WNPlane.projectInstance
variable {G T I J:Type} [Group G] {ev:T→G}

theorem binary_membership (m:Marking ev) (wp:WellNestedMCFG.IsWellNestedMCFL {w | read ev w=1})
    (A:Axes.System G) (d:A.Dir) (e:Expr G (I⊕J)) (S:Set (I→G)) (R:Set (J→G))
    (inside:∀x∈S,∀y∈R,e.eval (Sum.elim x y)∈commensuratorSubgroup (A.axis d))
    {x:I→G} {y:J→G} (cx:x∈Closure S) (cy:y∈Closure R) : e.eval (Sum.elim x y)∈commensuratorSubgroup (A.axis d) := by
  let E := commensuratorSubgroup (A.axis d)
  let U := {z:Unit→G | z ()∈E}
  have close := binary_closure (fun _:Unit => e) (U:=U) (fun x hx y hy => inside x hx y hy) cx cy
  let v : Expr G Unit := .var ()
  exact (mem_test m wp A d v _).mpr (close (commutation (A.axis d) v) (fun z hz => (mem_test m wp A d v z).mp hz))

theorem reference_coset (m:Marking ev) (wp:WellNestedMCFG.IsWellNestedMCFL {w | read ev w=1})
    (A:Axes.System G) (d:A.Dir) (e:Expr G (I⊕J)) (X:Family G I) (Y:Family G J)
    (gx:∀i,AdaptedBlock A (X.params.block i)) (gy:∀i,AdaptedBlock A (Y.params.block i))
    (inside:∀h k,e.eval (Sum.elim (X.value h) (Y.value k))∈commensuratorSubgroup (A.axis d))
    (h:X.params.Points) (k:Y.params.Points) :
    e.eval (Sum.elim (X.value h) (Y.value k))*
        (e.eval (Sum.elim (X.value X.params.origin) (Y.value Y.params.origin)))⁻¹∈Subgroup.zpowers (A.axis d) := by
  let tf := WellNestedWordProblem.Exchange.TorsionFinite.torsion_finite
  let value (h:X.params.Points) (k:Y.params.Points) := e.eval (Sum.elim (X.value h) (Y.value k))
  have varyX (k:Y.params.Points) : (fun h => value h k)∈algebra X.params.coord := by
    apply eval_mem X.params.coord (Y:=fun z h => Sum.elim (X.value h) (Y.value k) z) _ e
    intro z
    cases z with
    | inl i => exact X.polynomial i
    | inr j => exact constant _ (Y.value k j)
  have varyY : (fun k => value X.params.origin k)∈algebra Y.params.coord := by
    apply eval_mem Y.params.coord (Y:=fun z k => Sum.elim (X.value X.params.origin) (Y.value k) z) _ e
    intro z
    cases z with
    | inl i => exact constant _ (X.value X.params.origin i)
    | inr j => exact Y.polynomial j
  have left := cyclic_values tf m wp A (projection X.params) (adapted_bundle A _ gx) d
    (fun v => value v k) (varyX k) (fun v => inside v k) h
  have right := cyclic_values tf m wp A (projection Y.params) (adapted_bundle A _ gy) d
    (fun v => value X.params.origin v) varyY (inside X.params.origin) k
  have xl : value h k*(value X.params.origin k)⁻¹∈Subgroup.zpowers (A.axis d) := left
  have yr : value X.params.origin k*(value X.params.origin Y.params.origin)⁻¹∈Subgroup.zpowers (A.axis d) := right
  simpa only [mul_assoc,inv_mul_cancel_left] using (Subgroup.zpowers (A.axis d)).mul_mem xl yr

#print axioms binary_membership
#print axioms reference_coset
end WNPlane.CommensuratorSpines
