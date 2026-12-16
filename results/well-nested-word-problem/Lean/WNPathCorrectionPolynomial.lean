import WNPathCorrections
import WNPathPolynomialFamilies

/-! Algebraicity of the long idempotent-node interpolation formula in all
the old parameters and the newly introduced loop coordinates. -/
namespace WellNestedWordProblem.PathCoefficients.Families
open WellNestedWordProblem.PathShape WellNestedWordProblem.PathEquations WellNestedWordProblem.PathInterpolation WellNestedWordProblem.InverseLoops
attribute [local instance] WNPlane.projectInstance
variable {I G H J : Type} [Group G] {s : Shape I}

def tuple (X : J→H→G) (a : H→Gaps s.slots→G) := ∀k,(fun h => a h k)∈algebra X

private theorem compose_poly (idem : s*s=s) (X : J→H→G) (a c : H→Gaps s.slots→G)
    (ha : tuple X a) (hc : tuple X c) : tuple X (fun h => composeIdem idem (a h) (c h)) := by
  rintro ⟨i,k⟩
  let input (j : Gaps s.slots⊕Gaps s.slots) (h : H) := Sum.elim (a h) (c h) j
  have inc (j) : input j∈algebra X := by cases j with | inl k => exact ha k | inr k => exact hc k
  let k' : Fin (((s.slots i).flatMap s.slots).length+1) :=
    k.cast (congrArg (fun l : List I => l.length+1) (flattened idem i).symm)
  have out := eval_mem X inc (polys G s.slots s.slots ⟨i,k'⟩)
  change (fun h => (polys G s.slots s.slots ⟨i,k'⟩).eval (Sum.elim (a h) (c h)))∈_ at out
  change (fun h => compose (·*·) (a h) (c h) ⟨i,k'⟩)∈algebra X
  simpa only [eval_polys] using out

private theorem label_const (X : J→H→G) (u : I→G×G) : (fun _ : H => u)∈labelAlgebra X I :=
  fun k => ⟨constant X (u k).1,constant X (u k).2⟩

theorem correction_expression (idem : s*s=s) (S : Set (Gaps s.slots→G)) (X : J→H→G)
    (a c : H→Closure S) (a₀ : Closure S) (p : List (H→Closure S))
    (b₀ r : Gaps s.slots→G×G) (z : H→Gaps s.slots→G×G)
    (ha : tuple X (fun h => (a h).val)) (hc : tuple X (fun h => (c h).val))
    (hp : ∀ v∈p,tuple X (fun h => (v h).val)) (hz : z∈labelAlgebra X (Gaps s.slots)) (k) :
    ∃e : Expr G J,∀ h,corrected idem S (a h) (c h) a₀ (p.map (fun v => v h)) b₀ r (z h) k=
      e.eval (fun j => X j h) := by
  let A := labelAlgebra X (Gaps s.slots)
  let edge := edgeLabel idem S
  have edgeOk (v w : H→Closure S) (hv : tuple X (fun h => (v h).val)) (hw : tuple X (fun h => (w h).val)) :
      (fun h => edge (v h) (w h))∈A :=
    edges idem X _ _ hv (fun i => hw ⟨i,0⟩)
  have routeOk (q : List (H→Closure S)) (hq : ∀v∈q,tuple X (fun h => (v h).val))
      (b : H→Closure S) (hb : tuple X (fun h => (b h).val)) :
      (fun h => route edge (b h) (c h) (q.map (fun v => v h)))∈A := by
    induction q generalizing b with
    | nil => exact edgeOk b c hb hc
    | cons v q ih =>
      have hv := hq v (by simp)
      exact A.mul_mem (edgeOk b v hb hv) (ih (fun w hw => hq w (by simp [hw])) v hv)
  have b := A.mul_mem (routeOk p hp a ha) (A.inv_mem (edgeOk a c ha hc))
  have d := A.mul_mem (edgeOk a (fun _ => a₀) ha (fun i => constant X (a₀.val i)))
    (A.inv_mem (label_const X (edge a₀ a₀)))
  have inside := A.mul_mem (A.mul_mem (A.inv_mem (label_const X b₀)) (label_const X r)) hz
  have corr := A.mul_mem b (A.mul_mem (A.mul_mem d inside) (A.inv_mem d))
  apply (mem_iff_expression X _).mp
  exact action X _ _ corr (compose_poly idem X _ _ ha hc) k

#print axioms correction_expression
end WellNestedWordProblem.PathCoefficients.Families
