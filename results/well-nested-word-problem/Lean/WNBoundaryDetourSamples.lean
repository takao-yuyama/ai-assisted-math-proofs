import WNBoundaryAnnularPaths
import Mathlib.Order.Filter.Ultrafilter.Basic

namespace WellNestedWordProblem.Geometry.RayBoundary
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open Filter Set
attribute [local instance] Electric.Combing.toGroup
variable {G T:Type} [GroupLaw G] {ev:T→G}

def BoundedAnnularPath {X:Type} (D:Distance X) (c x y:X) (A L:Nat) := ∃(w:Nat→X) (k:Nat),
  w 0=x ∧ w k=y ∧ k≤L ∧ (∀j≤k,D.d c x≤D.d c (w j)+A) ∧ ∀j<k,D.d (w j) (w (j+1))≤1

theorem annular_translate (m:Marking ev) (g c x y:G) {A L:Nat}
    (path:BoundedAnnularPath (wordDistance m) c x y A L) :
    BoundedAnnularPath (wordDistance m) (g*c) (g*x) (g*y) A L := by
  obtain ⟨w,k,first,last,lk,out,edge⟩ := path
  have move (p q:G) : (wordDistance m).d (g*p) (g*q)=(wordDistance m).d p q :=
    MullerSchupp.CenterGeometry.dist_translate m.norm g p q
  exact ⟨fun j=>g*w j,k,congrArg (g*·) first,congrArg (g*·) last,lk,
    fun j hj=>by rw [move,move]; exact out j hj,fun j hj=>by rw [move]; exact edge j hj⟩

/-- Recenter bad annuli at their first endpoint. After extracting a
subsequence, the second endpoint is constant, while the length
allowance goes to infinity. -/
theorem bad_annuli (m:Marking ev) (A:Nat) (fails:¬AnnularPaths (wordDistance m) 1 A) :
    ∃(z:G) (c:Nat→G),∀n,(wordDistance m).d (c n) 1=(wordDistance m).d (c n) z ∧
      ¬BoundedAnnularPath (wordDistance m) (c n) 1 z A n := by
  classical
  let O := wordDistance m
  have uniformForm : (∀M:Nat,∃L:Nat,∀x y:G,O.d 1 x=O.d 1 y → O.d x y≤M →
      BoundedAnnularPath O 1 x y A L) → AnnularPaths O 1 A := by
    intro h M
    obtain ⟨L,paths⟩ := h M
    refine ⟨L,fun x y R dx dy d=>?_⟩
    obtain ⟨w,k,first,last,lk,out,edge⟩ := paths x y (dx.trans dy.symm) d
    exact ⟨w,k,first,last,lk,dx ▸ out,edge⟩
  have failed : ¬(∀M:Nat,∃L:Nat,∀x y:G,O.d 1 x=O.d 1 y → O.d x y≤M →
      BoundedAnnularPath O 1 x y A L) := fun h=>fails (uniformForm h)
  push Not at failed
  obtain ⟨M,bad⟩ := failed
  choose x y radius gap none using bad
  let z (n:Nat) := (x n)⁻¹*y n
  let U := Ultrafilter.of (atTop:Filter Nat)
  let B := (MullerSchupp.Treewidth.finiteBall m 1 M).toFinset
  have pool : ∀ᶠ n in U,∃v∈(B:Set G),z n=v := by
    apply Filter.Eventually.of_forall
    intro n
    refine ⟨z n,List.mem_toFinset.mpr (MullerSchupp.Treewidth.contains_ball m 1 _ _ ?_),rfl⟩
    have e := MullerSchupp.CenterGeometry.dist_translate m.norm (x n)⁻¹ (x n) (y n)
    change O.d ((x n)⁻¹*x n) (z n)=O.d (x n) (y n) at e
    change O.d 1 (z n)≤M
    rw [inv_mul_cancel] at e; rw [e]; exact gap n
  obtain ⟨v,_,steady⟩ := (Ultrafilter.eventually_exists_mem_iff B.finite_toSet).mp pool
  have sel (k:Nat) : ∃n,k≤n ∧ z n=v :=
    (((eventually_ge_atTop k).filter_mono (Ultrafilter.of_le _)).and steady).exists
  choose next later same using sel
  refine ⟨v,fun k=>(x (next k))⁻¹,?_⟩
  intro k
  let n := next k
  have zv : z n=v := same k
  have moved (u w:G) : O.d ((x n)⁻¹*u) ((x n)⁻¹*w)=O.d u w := MullerSchupp.CenterGeometry.dist_translate m.norm _ _ _
  constructor
  · have l := moved 1 (x n); have r := moved 1 (y n)
    change O.d (x n)⁻¹ 1=O.d (x n)⁻¹ v
    rw [←zv]; dsimp [z]
    rw [mul_one,inv_mul_cancel] at l; rw [mul_one] at r
    exact l.trans ((radius n).trans r.symm)
  · intro path
    have back := annular_translate m (x n) _ _ _ path
    change BoundedAnnularPath O (x n*(x n)⁻¹) (x n*1) (x n*v) A k at back
    have id : x n*v=y n := by rw [←zv]; dsimp [z]; group
    rw [mul_inv_cancel,mul_one,id] at back
    obtain ⟨w,t,first,last,cap,out,step⟩ := back
    exact none n ⟨w,t,first,last,cap.trans (later k),out,step⟩

end WellNestedWordProblem.Geometry.RayBoundary
#print axioms WellNestedWordProblem.Geometry.RayBoundary.bad_annuli
