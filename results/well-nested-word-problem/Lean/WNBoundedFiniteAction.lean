import WNPlaneVirtualCentralizer
import Mathlib.GroupTheory.Index
import Mathlib.SetTheory.Cardinal.Finite

/-! A uniform bound on orders of finite subgroups makes every locally
finite subgroup finite. A torsion-free subgroup of finite index supplies
this bound through the action on its cosets. -/
namespace WNPlane.VirtualCentralizer
variable {G:Type} [Group G]

def BoundedFiniteSubgroups (G:Type) [Group G] : Prop :=
  ∃B:ℕ,∀J:Subgroup G,Finite J→Nat.card J≤B

theorem finite_of_locally_finite (bounded:BoundedFiniteSubgroups G) (K:Subgroup G)
    (loc:∀J:Subgroup G,J≤K→J.FG→Finite J) : Finite K := by
  classical
  obtain ⟨B,hB⟩ := bounded
  by_contra fail
  have : Infinite K := not_finite_iff_infinite.mp fail
  obtain ⟨F,sz⟩ := Infinite.exists_subset_card_eq K (B+1)
  let Y := F.image K.subtype
  let J := Subgroup.closure (Y:Set G)
  have inside:J≤K := (Subgroup.closure_le _).mpr (by
    intro x hx
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hx
    exact k.property)
  have small:Finite J := loc J inside ⟨Y,rfl⟩
  let lift (x:F) : J := ⟨x.val.val,Subgroup.subset_closure (Finset.mem_image.mpr ⟨x.val,x.property,rfl⟩)⟩
  have inj:Function.Injective lift := fun x y h => Subtype.ext (Subtype.ext (congrArg (fun z:J => (z:G)) h))
  have le := (Nat.card_le_card_of_injective lift inj).trans (hB J small)
  simp [Nat.card_eq_fintype_card,sz] at le

theorem finite_action_of_bounded (bounded:BoundedFiniteSubgroups G) : FiniteAction G := by
  intro L K _ norm loc
  have : Finite K := finite_of_locally_finite bounded K loc
  have : Finite (MulAut K) := Finite.of_injective (fun e:MulAut K => (e:K→K)) (fun _ _ h => MulEquiv.ext (congrFun h))
  infer_instance

theorem bounded_of_torsionfree_index (N:Subgroup G) [N.FiniteIndex]
    (free:∀x∈N,IsOfFinOrder x→x=1) : BoundedFiniteSubgroups G := by
  refine ⟨Nat.card (G⧸N.normalCore),?_⟩
  intro J fin
  let _ : Finite J := fin
  let f := (QuotientGroup.mk' N.normalCore).comp J.subtype
  apply Nat.card_le_card_of_injective f
  apply f.ker_eq_bot_iff.mp
  apply le_antisymm _ bot_le
  intro j h
  have core : (j:G)∈N.normalCore := (QuotientGroup.eq_one_iff _).mp h
  obtain ⟨n,pos,eq⟩ := (isOfFinOrder_of_finite j).exists_pow_eq_one
  have tors : IsOfFinOrder (j:G) := isOfFinOrder_iff_pow_eq_one.mpr ⟨n,pos,congrArg (fun z:J => (z:G)) eq⟩
  exact (Subgroup.mem_bot).mpr (Subtype.ext (free j (N.normalCore_le core) tors))

theorem finite_action_of_torsionfree_index (N:Subgroup G) [N.FiniteIndex]
    (free:∀x∈N,IsOfFinOrder x→x=1) : FiniteAction G :=
  finite_action_of_bounded (bounded_of_torsionfree_index N free)

#print axioms finite_action_of_torsionfree_index
end WNPlane.VirtualCentralizer
