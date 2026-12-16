import WellNestedWordProblem.MalnormalSpecialQuotients.PrincipalBoundaryBankStabilizers
import WellNestedWordProblem.MalnormalSpecialQuotients.IncidentDartFamilies

/-! Transport the actual two boundary banks to the chosen
vertex-orbit representatives. The bank-mate isometry then
intertwines their marked incidence actions. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

open MullerSchupp.GroupComparisons (GroupLaw)
open SimpleGraph WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Walls WellNestedWordProblem.Geometry.Walls.CubicalCenter
open WellNestedWordProblem.MalnormalSpecialQuotients.Hull WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling
open scoped Pointwise
attribute [local instance] Electric.Combing.toGroup
noncomputable section
set_option quotPrecheck false

variable {G V : Type} [GroupLaw G] [MulAction G V] {X : SimpleGraph V} {seeds : List (Set G)}
variable (tree : X.IsTree) (moves : WNPlane.TreeAction.Preserves G X)
variable (project : G → V) (projectMoves : ∀ g h : G,project (g*h)=g • project h)
variable (distinct : Function.Injective (transverseTrace (X:=X) project))
variable (included : ∀ d : X.Dart, transverseTrace project d∈orbits seeds)
variable (disc : Discrete seeds)
local notation "Bank" => (transverseDualBank project tree distinct included)
local notation "D" => (regionDistance (principal seeds 1))
variable (e : X.Dart)
local notation "left" => ((markedIncidentDart moves e.adj (vertexClass G e.fst) ⟨false,rfl⟩).val)
local notation "right" => ((markedIncidentDart moves e.adj (vertexClass G e.snd) ⟨true,rfl⟩).val)

include moves projectMoves disc in
private def bankTranslationEquiv (g : G) (a b : X.Dart) (eq : translateTreeDart moves g a=b) :
    Bank a ≃ Bank b := by
  let _ := vertexAction disc
  have reads : g • Bank a=Bank b :=
    (principal_boundary_bank_moves tree moves project projectMoves distinct included disc g a).trans (congrArg Bank eq)
  exact {
    toFun := fun x=>⟨g • x.val, Eq.mp (congrArg (fun bank => g • x.val ∈ bank) reads)
      (Set.smul_mem_smul_set x.property)⟩
    invFun := fun x=>⟨g⁻¹ • x.val,by
      have back := congrArg (g⁻¹ • ·) reads
      rw [inv_smul_smul] at back
      exact Eq.mp (congrArg (fun bank => g⁻¹ • x.val ∈ bank) back.symm)
        (Set.smul_mem_smul_set x.property)⟩
    left_inv := fun x=>Subtype.ext (inv_smul_smul _ _)
    right_inv := fun x=>Subtype.ext (smul_inv_smul _ _) }

private theorem first_incident_recovers_original_dart :
    translateTreeDart moves (vertexTransport G e.fst) left=e := by
  apply Dart.ext
  exact Prod.ext (vertex_transport_smul G e.fst) (smul_inv_smul (vertexTransport G e.fst) e.snd)

private theorem second_incident_recovers_original_dart :
    translateTreeDart moves (vertexTransport G e.snd) right=e.symm := by
  apply Dart.ext
  exact Prod.ext (vertex_transport_smul G e.snd) (smul_inv_smul (vertexTransport G e.snd) e.fst)

include moves projectMoves in
theorem marked_end_banks_have_equivariant_common_chart :
    letI := vertexAction disc
    ∃ f : Bank left ≃ Bank right,
      (∀ x y, (D).d (f x).val (f y).val=(D).d x.val y.val) ∧
      ∀ (h : edgeGroup G e.fst e.snd) (x y : Bank left),
        (firstOrbitIncidence e.fst e.snd h).val • x.val=y.val ↔
          (secondOrbitIncidence e.fst e.snd h).val • (f x).val=(f y).val := by
  let _ := vertexAction disc
  let t := vertexTransport G e.fst
  let s := vertexTransport G e.snd
  let TL := bankTranslationEquiv tree moves project projectMoves distinct included disc t left e
    (first_incident_recovers_original_dart moves e)
  let TR := bankTranslationEquiv tree moves project projectMoves distinct included disc s right e.symm
    (second_incident_recovers_original_dart moves e)
  obtain ⟨F,iso,natural⟩ := transverse_dual_banks_have_equivariant_common_chart tree moves disc project
    projectMoves distinct included e
  let chart := TL.trans (F.trans TR.symm)
  have transfer (a : G) (x y : Vertices seeds) :
      (D).d (a • x) (a • y)=(D).d x y :=
    translated_distance a (x.property.symm.trans y.property)
  refine ⟨chart,fun x y=>?_ ,?_⟩
  · calc
      _ = (D).d (F (TL x)).val (F (TL y)).val := transfer s⁻¹ _ _
      _ = (D).d (TL x).val (TL y).val := iso _ _
      _ = _ := transfer t _ _
  · intro h x y
    have read₁ : (firstOrbitIncidence e.fst e.snd h).val=t⁻¹*h.val*t := by
      change MulAut.conj t⁻¹ h.val=t⁻¹*h.val*t
      rw [MulAut.conj_apply,inv_inv]
    have read₂ : (secondOrbitIncidence e.fst e.snd h).val=s⁻¹*h.val*s := by
      change MulAut.conj s⁻¹ h.val=s⁻¹*h.val*s
      rw [MulAut.conj_apply,inv_inv]
    have matchL : ((firstOrbitIncidence e.fst e.snd h).val • x.val=y.val) ↔
        h.val • (TL x).val=(TL y).val := by
      change (firstOrbitIncidence e.fst e.snd h).val • x.val=y.val ↔ h.val • (t • x.val)=t • y.val
      have rearrange : t • ((firstOrbitIncidence e.fst e.snd h).val • x.val) = h.val • (t • x.val) := by
        rw [←mul_smul,←mul_smul,read₁]
        rw [show t*(t⁻¹*h.val*t)=h.val*t by group]
      rw [←rearrange]
      exact (MulAction.injective t).eq_iff.symm
    have matchR : ((secondOrbitIncidence e.fst e.snd h).val • (chart x).val=(chart y).val) ↔
        h.val • (F (TL x)).val=(F (TL y)).val := by
      change (secondOrbitIncidence e.fst e.snd h).val • (s⁻¹ • (F (TL x)).val)=
        s⁻¹ • (F (TL y)).val ↔ _
      rw [read₂]
      rw [←mul_smul,show (s⁻¹*h.val*s)*s⁻¹=s⁻¹*h.val by group,mul_smul]
      exact (MulAction.injective s⁻¹).eq_iff
    exact matchL.trans ((natural h (TL x) (TL y)).trans matchR.symm)

end
end WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls.marked_end_banks_have_equivariant_common_chart
