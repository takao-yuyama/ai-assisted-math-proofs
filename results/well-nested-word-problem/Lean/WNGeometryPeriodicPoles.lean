import WNGeometryCyclicLimitPoints
import WNGeometryCrossingPowers
import WNLocallyQuasiconvexGroup

/-! Two distinct points fixed by an infinite-order element in a group
with a well-nested grammar are its actual positive and negative poles,
up to exchanging the chosen generator for its inverse. -/
namespace WellNestedWordProblem.Geometry.RayBoundary
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex
attribute [local instance] Electric.Combing.toGroup
variable {G T:Type} [GroupLaw G] {ev:T→G}
variable (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
local notation "Y" => Boundary (wordDistance m) (1:G)
local notation "β" => boundaryAction m C hyp

include C hyp in
theorem exists_power_poles
    (wp:WellNestedMCFG.IsWellNestedMCFL {w | MullerSchupp.GrammarDifferences.read ev w=1})
    (d:G) (di:Function.Injective (fun z:Int=>d^z)):
    ∃p q:Y,p≠q ∧ Shadows m (repr p) (fun n=>d^n) ∧ Shadows m (repr q) (fun n=>d⁻¹^n):=by
  let H:=Subgroup.zpowers d
  have fg:H.FG:=⟨{d},by simp [H,Subgroup.zpowers_eq_closure]⟩
  obtain ⟨Q,qc⟩:=WellNestedWordProblem.Classification.locally_quasiconvex m wp H fg
  obtain ⟨p,⟨D,near⟩,_,_,_⟩:=two_cyclic_limit_points m C hyp d di Q qc
  have track (i:Nat):∃e:Int,(wordDistance m).d ((repr p).pt i) (1*d^e)≤D:=by
    obtain ⟨h,hh,r⟩:=near i;obtain ⟨e,rfl⟩:=Subgroup.mem_zpowers_iff.mp hh
    exact ⟨e,by simpa only [one_mul] using r⟩
  choose e good using track
  obtain ⟨sign,shadow⟩:=near_one_axis m (repr p) 1 d di e D good
  let t:=axisGenerator 1 d sign
  have pick:t=d ∨ t=d⁻¹:=by cases sign <;> simp [t,axisGenerator]
  obtain ⟨ti,pos,_⟩:=tracks_axis_generator m C hyp p 1 d sign di shadow
  obtain ⟨q,qp,neg⟩:=opposite_endpoint m C hyp p ti pos
  change Shadows m (repr q) (fun n=>t⁻¹^n) at neg
  rcases pick with eq|eq
  · exact ⟨p,q,qp.symm,eq ▸ pos,eq ▸ neg⟩
  · refine ⟨q,p,qp,?_,eq ▸ pos⟩
    simpa only [eq,inv_inv] using neg

theorem poles_of_fixed_pair
    (wp:WellNestedMCFG.IsWellNestedMCFL {w | MullerSchupp.GrammarDifferences.read ev w=1})
    (d:G) (di:Function.Injective (fun z:Int=>d^z)) {a b:Y} (ab:a≠b) (da:β d a=a) (db:β d b=b):
    ∃c:G,(c=d ∨ c=d⁻¹) ∧ Function.Injective (fun z:Int=>c^z) ∧
      Shadows m (repr a) (fun n=>c^n) ∧ Shadows m (repr b) (fun n=>c⁻¹^n):=by
  obtain ⟨p,q,_,pos,neg⟩:=exists_power_poles m C hyp wp d di
  let t:=d
  have pick:t=d ∨ t=d⁻¹:=Or.inl rfl
  have ti:Function.Injective (fun z:Int=>t^z):=di
  have inverse {u:G} {x:Y} (h:β u x=x):β u⁻¹ x=x:=by
    have same:=congrArg (β u⁻¹) h
    change (β u⁻¹*β u) x=β u⁻¹ x at same
    simpa only [←map_mul,inv_mul_cancel,map_one,Homeomorph.one_apply] using same.symm
  have fixes {x:Y} (h:β d x=x):β t x=x:=pick.elim (fun eq=>eq.symm ▸ h) (fun eq=>eq.symm ▸ inverse h)
  have classify {x:Y} (h:β d x=x):x=p ∨ x=q:=CyclicWallTree.fixed_power_poles m C hyp ti pos neg 1 one_pos x
    (by simpa only [pow_one] using fixes h)
  have sa:=classify da;have sb:=classify db
  rcases sa with rfl|rfl <;> rcases sb with rfl|rfl
  · exact (ab rfl).elim
  · exact ⟨t,pick,ti,pos,neg⟩
  · have back:t⁻¹=d ∨ t⁻¹=d⁻¹:=by rcases pick with eq|eq <;> simp [eq]
    have ii:Function.Injective (fun z:Int=>t⁻¹^z):=by intro i j eqq;exact ti (by simpa using eqq)
    exact ⟨t⁻¹,back,ii,neg,by simpa only [inv_inv] using pos⟩
  · exact (ab rfl).elim

#print axioms poles_of_fixed_pair
end WellNestedWordProblem.Geometry.RayBoundary
