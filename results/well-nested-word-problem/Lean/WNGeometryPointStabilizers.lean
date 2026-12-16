import WNGeometryPeriodicPoles
import WNGeometryPairStabilizer
import WNPlaneHyperbolicTorsion
import WNExchangeTorsionFinite
import WNPlaneMapDiscrepancy

/-! Stabilizers of single points for the real boundary action of a group
with a well-nested word problem are virtually cyclic. A subgroup fixing
three distinct points is finite, with no finite generation assumption. -/
namespace WellNestedWordProblem.Geometry.RayBoundary
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open Set
attribute [local instance] Electric.Combing.toGroup
variable {G T:Type} [GroupLaw G] {ev:T→G}
variable (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
local notation "Y" => Boundary (wordDistance m) (1:G)
local notation "β" => boundaryAction m C hyp

theorem poles_fixed_together {g:G} (gi:Function.Injective (fun z:Int=>g^z)) {p q:Y}
    (gp:Shadows m (repr p) (fun n=>g^n)) (gq:Shadows m (repr q) (fun n=>g⁻¹^n)) (d:G):
    β d p=p ↔ β d q=q:=by
  have ii:Function.Injective (fun z:Int=>g⁻¹^z):=by intro i j e;exact gi (by simpa using e)
  rw [show (β d) p=move m C hyp d p from rfl,show (β d) q=move m C hyp d q from rfl,fixes_power_iff m C hyp gi gp,fixes_power_iff m C hyp ii gq]
  constructor
  · rintro ⟨k,hk,e⟩;exact ⟨k,hk,by simpa only [inv_pow] using (show Commute d (g^k) from e).inv_right.eq⟩
  · rintro ⟨k,hk,e⟩;exact ⟨k,hk,by simpa only [inv_pow,inv_inv] using (show Commute d (g⁻¹^k) from e).inv_right.eq⟩

include C hyp in
theorem finite_periodic_subgroup (wp:WellNestedMCFG.IsWellNestedMCFL {w | MullerSchupp.GrammarDifferences.read ev w=1}) (H:Subgroup G)
    (periodic:∀x∈H,IsOfFinOrder x):Finite H:=by
  apply WNPlane.VirtualCentralizer.finite_of_locally_finite (WNPlane.HyperbolicTorsion.bounded m hyp) H
  intro J sub fg
  let _ : Group.FG J:=(Group.fg_iff_subgroup_fg J).mpr fg
  apply WNPlane.MapDirections.torsion_subgroup WellNestedWordProblem.Exchange.TorsionFinite.torsion_finite (TreeAdjoiningLanguages.MonoidWordMarking.ofSymmetric m) wp J
  intro x;obtain ⟨n,pos,e⟩:=(periodic x (sub x.property)).exists_pow_eq_one
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n,pos,Subtype.ext e⟩

theorem point_stabilizer_elementary (wp:WellNestedMCFG.IsWellNestedMCFL {w | MullerSchupp.GrammarDifferences.read ev w=1})
    (H:Subgroup G) (p:Y) (fix:∀g∈H,β g p=p):Group.IsVirtuallyCyclic H:=by
  by_cases tor:∀x∈H,IsOfFinOrder x
  · let _ : Finite H:=finite_periodic_subgroup m C hyp wp H tor;infer_instance
  push Not at tor
  obtain ⟨g,hg,inf⟩:=tor
  have gi:Function.Injective (fun z:Int=>g^z):=injective_zpow_iff_not_isOfFinOrder.mpr inf
  obtain ⟨a,b,ab,ga,gb⟩:=exists_power_poles m C hyp wp g gi
  let E:=boundaryStab β ({a,b}:Set Y)
  obtain ⟨eg,fi⟩:=pole_stabilizer_index m C hyp gi ab ga gb
  let z:E:=⟨g,eg⟩
  let _ : Group.IsVirtuallyCyclic E:=⟨⟨Subgroup.zpowers z,inferInstance,fi⟩⟩
  have which:p=a ∨ p=b:=CyclicWallTree.fixed_power_poles m C hyp gi ga gb 1 one_pos p (by simpa using fix _ hg)
  have inside:H≤E:=by
    intro d hd
    have eq:=poles_fixed_together m C hyp gi ga gb d
    have fp:=fix d hd
    have both:β d a=a ∧ β d b=b:=by
      rcases which with rfl|rfl
      · exact ⟨fp,eq.mp fp⟩
      · exact ⟨eq.mpr fp,fp⟩
    change β d '' ({a,b}:Set Y)={a,b};simp [both.1,both.2]
  exact Group.IsVirtuallyCyclic.of_injective (Subgroup.inclusion inside) (Subgroup.inclusion_injective inside)

theorem triple_stabilizer_finite (wp:WellNestedMCFG.IsWellNestedMCFL {w | MullerSchupp.GrammarDifferences.read ev w=1})
    (H:Subgroup G) (t:Triple Y) (fix:∀g∈H,β g t.a=t.a ∧ β g t.b=t.b ∧ β g t.c=t.c):Finite H:=by
  apply finite_periodic_subgroup m C hyp wp
  intro g hg
  by_contra inf
  have gi:Function.Injective (fun z:Int=>g^z):=injective_zpow_iff_not_isOfFinOrder.mpr inf
  obtain ⟨a,b,_,ga,gb⟩:=exists_power_poles m C hyp wp g gi
  have poles {x:Y} (h:β g x=x):x=a ∨ x=b:=CyclicWallTree.fixed_power_poles m C hyp gi ga gb 1 one_pos x (by simpa using h)
  obtain ⟨f₁,f₂,f₃⟩:=fix g hg
  rcases poles f₁ with a₁|a₁ <;> rcases poles f₂ with a₂|a₂ <;> rcases poles f₃ with a₃|a₃ <;>
    first | exact t.ab (a₁.trans a₂.symm) | exact t.ac (a₁.trans a₃.symm) | exact t.bc (a₂.trans a₃.symm)

#print axioms point_stabilizer_elementary
#print axioms triple_stabilizer_finite
end WellNestedWordProblem.Geometry.RayBoundary
