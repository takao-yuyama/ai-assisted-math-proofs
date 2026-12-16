import WNPlaneEvaluationAction
import WNEndpointProduct

/-! The evaluation, action and faithfulness used in the endpoint
identity now come from the actual prepared variables of the path
interpolation. Each blue coefficient has a formal word with its actual
identity evaluation as the constant on the right. -/
namespace WNPlane.EvaluationProduct
open Monoid.CoprodI VirtualCentralizer WellNestedWordProblem.PathCoefficients.Families
open TreeAdjoiningLanguages.MonoidWordMarking (Marking)
open MullerSchupp.GrammarDifferences (read)
open WellNestedMCFG
attribute [local instance] WNPlane.projectInstance
variable {F G I T:Type} [Group F] [Group G]

theorem identity_eval (A:Axes.System G) (f:I→F→*G) (w:Formal A f) : Ev A f 1 w=1 := by
  have eq : Ev A f 1=(1:Formal A f→*G) := by
    apply ext_hom
    intro i
    apply MonoidHom.ext
    intro t; cases i <;> simp [Ev,evaluate,evaluateLetter]
  exact DFunLike.congr_fun eq w

theorem blue_word (A:Axes.System G) (f:I→F→*G) (prep:Adapted A f) (p:F→G)
    (poly:p∈algebra (fun i x => f i x)) : ∃W:Formal A f,∀h,p h=Ev A f h W*p 1 := by
  apply lift_blue (fun i x => f i x) (1:F) (fun i => map_one _) (allEv A f) _ poly
  intro c i
  obtain ⟨w,rep⟩ := coordinate_word A f prep i
  exact ⟨translate A f c w,funext (fun h => (translate_eval A f c w h).trans (by rw [rep]))⟩

theorem lift_family (A:Axes.System G) {K:Type} (P:Family G K)
    (good:∀v,AdaptedBlock A (P.params.block v)) (k:K) :
    ∃W:Formal A (projection P.params),∀h,P.value h k=Ev A (projection P.params) h W*P.value P.params.origin k :=
  blue_word A (projection P.params) (adapted_bundle A _ good) _ (P.polynomial k)

theorem circuit [Group.FG F] (tf:TorsionFiniteWP) {ev:T→G} (m:Marking ev)
    (wp:IsWellNestedMCFL {w | read ev w=1}) (A:Axes.System G) (f:I→F→*G) (prep:Adapted A f)
    (l:List (Formal A f×G)) (closed:∀h:F,(l.map (fun q => Ev A f h q.1*q.2)).prod=1) :
    (WellNestedWordProblem.EndpointProduct.route (action (allEv_injective tf m wp A f prep)) 1 l).prod=1 :=
  WellNestedWordProblem.EndpointProduct.cyclic_identity (action (allEv_injective tf m wp A f prep)) (allEv A f)
    (allEv_injective tf m wp A f prep) (fun c w h => translate_eval A f c w h) 1 l
    (fun q _ => identity_eval A f q.1) closed

#print axioms lift_family
#print axioms circuit
end WNPlane.EvaluationProduct
