import WNPlaneHyperbolicTorsion
import Mathlib.Data.ZMod.QuotientGroup

/-! Finite quotient separation is needed only on the finite ball of
possible torsion representatives. It produces an explicit finite-index
normal subgroup containing no nonidentity finite-order element. -/
namespace WNPlane.HyperbolicTorsion
open WellNestedWordProblem.Geometry
open MullerSchupp.CenterGeometry (Marking)
attribute [local instance] WNPlane.projectInstance
variable {G T:Type} [Group G] {ev:T→G}

theorem torsionfree_index (m:Marking ev) {C:ℕ} (hyp:Rips.FourPoint (wordDistance m) C)
    (separate:∀x∈ball m (2*C+1),x≠1→IsOfFinOrder x→∃L:FiniteIndexNormalSubgroup G,x∉L) :
    ∃H:Subgroup G,H.Normal ∧ H.FiniteIndex ∧ ∀x∈H,IsOfFinOrder x→x=1 := by
  classical
  let B := ball m (2*C+1)
  let I := {x:B // x.val≠1 ∧ IsOfFinOrder x.val}
  let L (i:I) := (separate i.val i.val.property i.property.1 i.property.2).choose
  let H := ⨅i:I,(L i).toSubgroup
  have finite : H.FiniteIndex := Subgroup.finiteIndex_iInf (fun i => (L i).isFiniteIndex')
  have normal : H.Normal := ⟨fun x hx g => Subgroup.mem_iInf.mpr (fun i => (L i).isNormal'.conj_mem x (Subgroup.mem_iInf.mp hx i) g)⟩
  refine ⟨H,normal,finite,?_⟩
  intro x hx tor
  by_contra ne
  let _ : Finite (Subgroup.zpowers x) := tor.finite_zpowers
  obtain ⟨g,into⟩ := conjugate_into_ball m hyp (Subgroup.zpowers x)
  let y := MulAut.conj g⁻¹ x
  have prod : y=g⁻¹*x*g := by simp [y,MulAut.conj_apply]
  have ys : y∈B := prod ▸ into x (Subgroup.mem_zpowers x)
  have yn : y≠1 := fun e => ne ((MulAut.conj g⁻¹).injective (e.trans (map_one _).symm))
  have yt : IsOfFinOrder y := by
    obtain ⟨n,pos,eq⟩ := tor.exists_pow_eq_one
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n,pos,(map_pow (MulAut.conj g⁻¹) x n).symm.trans ((congrArg (MulAut.conj g⁻¹) eq).trans (map_one _))⟩
  let i:I := ⟨⟨y,ys⟩,yn,yt⟩
  have member : y∈H := by simpa [y,MulAut.conj_apply] using normal.conj_mem x hx g⁻¹
  exact (separate i.val i.val.property i.property.1 i.property.2).choose_spec (Subgroup.mem_iInf.mp member i)

theorem residually_finite [Group.ResiduallyFinite G] (m:Marking ev) {C:ℕ} (hyp:Rips.FourPoint (wordDistance m) C) :
    ∃H:Subgroup G,H.Normal ∧ H.FiniteIndex ∧ ∀x∈H,IsOfFinOrder x→x=1 :=
  torsionfree_index m hyp (fun x _ ne _ => Group.exists_finiteIndexNormalSubgroup_notMem x ne)

#print axioms residually_finite
end WNPlane.HyperbolicTorsion
