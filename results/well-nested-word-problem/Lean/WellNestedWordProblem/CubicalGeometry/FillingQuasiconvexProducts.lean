import WellNestedWordProblem.CubicalGeometry.FillingFactorCosets
import WellNestedWordProblem.CubicalGeometry.FillingShortcutGeometry
import WellNestedWordProblem.CubicalGeometry.FillingHyperbolicFillings

/-! Bounded products of the original quasiconvex cell groups lift
through the deepest filling, at arbitrary height. Each fixed factor,
each variable factor's quotient image, and its prescribed subgroup
coset are all retained. -/
namespace WellNestedWordProblem.CubicalGeometry.Depth
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.Walls.CubicalCenter
open WellNestedWordProblem.CubicalGeometry.Depth.FillingWords
attribute [local instance] Electric.Combing.toGroup
variable {G T I : Type} [GroupLaw G] [Fintype I] {ev : T→G} {H : I→Subgroup G} [DecidableEq (Coset H)]

abbrev Factor (H : I→Subgroup G) := G ⊕ ((j : I) × H j)

def factorValue : Factor H→G
  | .inl g => g
  | .inr ⟨_,x⟩ => x.val

noncomputable def factorCost (m : Marking ev) : Factor H→Nat
  | .inl g => m.norm.len g
  | .inr _ => 1

def factorSet {A : Type} [Group A] (π : G→*A) (K : (j:I)→Subgroup (H j)) : Factor H→Set G
  | .inl g => {g}
  | .inr ⟨j,x⟩ => specified π K j x

def ProductsPreserved (m : Marking ev) (F : Family H) {K : (j:I)→Subgroup (H j)}
    {bad : (c : F.configs)→Finset (setwise G c.val)} (f : Filling F K bad) (n : Nat) : Prop :=
  ∀s : List (Factor H),(s.map (factorCost m)).sum≤n → (s.map factorValue).prod∈f.kernel →
    ∃z : List G, List.Forall₂ (fun a g => g∈factorSet (QuotientGroup.mk' f.kernel) K a) s z ∧ z.prod=1

theorem product_depth_of_quasiconvex (m : Marking ev) (C : Nat) (hyp : Rips.FourPoint (wordDistance m) C)
    (qc : ∀i,∃Q,IsQuasiconvex m (H i) Q) (F : Family H) :
    ∀n : Nat,∃d : Nat,∀{K : (j:I)→Subgroup (H j)} {bad : (c:F.configs)→Finset (setwise G c.val)}
      (f : Filling F K bad),Deep m (fun c => (f.N c).toSubgroup) d → ProductsPreserved m F f n := by
  classical
  let P (c : F.configs) := setwise G c.val
  have existsQ (c : F.configs) : ∃Q,IsQuasiconvex m (P c) Q := by
    exact setwise_convex m C hyp H qc c.val
  choose q cp using existsQ
  let Q := Finset.univ.sup q
  have pc (c) : IsQuasiconvex m (P c) Q := by
    intro a a0 a1 j hj
    obtain ⟨x,hx,length⟩ := cp c a a0 a1 j hj
    exact ⟨x,hx,length.trans (Finset.le_sup (f:=q) (Finset.mem_univ c))⟩
  choose k ch using qc
  let S := Finset.univ.sup k
  have hc (i) : IsQuasiconvex m (H i) S := by
    intro a a0 a1 j hj
    obtain ⟨x,hx,length⟩ := ch i a a0 a1 j hj
    exact ⟨x,hx,length.trans (Finset.le_sup (f:=k) (Finset.mem_univ i))⟩
  have am (c b : F.configs) (r : G) (live : Infinite (P c⊓(P b).map (MulAut.conj r).toMonoidHom : Subgroup G)) :
      c=b ∧ r∈P c := by
    obtain ⟨eq,mem⟩ := F.almost_malnormal c.val c.property b.val b.property r live
    exact ⟨Subtype.ext eq.symm,mem⟩
  obtain ⟨B,chooseWord⟩ := incident_spellings C Q S hyp pc hc am
  let v := shortcutMarking m P B
  obtain ⟨δ,M,hyper,convex⟩ := shortcut_geometry C Q B hyp pc
  obtain ⟨D,lift_⟩ := constraint_products (A:=Factor H) δ M hyper convex am
  intro n
  refine ⟨max 1 B*(D*(6+n)),?_⟩
  intro K bad f depth s bound killed
  let N (c : F.configs) := (f.N c).toSubgroup
  let π := QuotientGroup.mk' f.kernel
  let U := factorSet π K
  have ker : f.kernel=Subgroup.normalClosure (relations P N) := by
    apply congrArg Subgroup.normalClosure
    ext x
    exact ⟨fun ⟨c,h,mem,e⟩ => ⟨c,⟨h,mem⟩,e⟩,fun ⟨c,h,e⟩ => ⟨c,h.val,h.property,e⟩⟩
  have kills (c : F.configs) (t : P c) (ht : t∈N c) : π t.val=1 :=
    (QuotientGroup.eq_one_iff _).mpr (ker ▸ Subgroup.subset_normalClosure (show t.val∈relations P N from ⟨c,⟨t,ht⟩,rfl⟩))
  have prep (a : Factor H) (x : G) (ok : x∈U a) : ∃w : List (Letter P),read w=x ∧ PreparedFactor v N (U a) (factorCost m a) w := by
    cases a with
    | inl g =>
      obtain rfl : x=g := ok
      obtain ⟨w,eq,mem,⟨W,flat,size,good⟩,stable⟩ := rigid_factor v P N x
      exact ⟨w,eq,mem,⟨W,flat,size.trans (shortcut_shorter m P B x),good⟩,stable⟩
    | inr a =>
      obtain ⟨j,h⟩ := a
      have accepted : x∈specified π K j h := ok
      obtain ⟨g,rep,_,_⟩ := accepted
      obtain ⟨w,eq,straight,inc⟩ := chooseWord j g
      have value := eq.trans rep
      refine ⟨w,value,variable_factor π j h w straight (value ▸ ok) inc kills ?_⟩
      intro c t overlap z mem
      obtain ⟨a,ha,ea⟩ := f.incident c j t⁻¹ overlap z mem
      exact ⟨a,ha,by simpa using ea⟩
  have feasible (s : List (Factor H)) : List.Forall₂ (fun a g => g∈U a) s (s.map factorValue) := by
    induction s with
    | nil => exact .nil
    | cons h s ih =>
      refine .cons ?_ ih
      cases h with | inl => rfl | inr a => exact specified_start π K a.1 a.2
  exact lift_ n (fun c => (f.N c).isNormal') (shortcut_deep B depth) U (factorCost m) prep s bound _
    (feasible s) (ker ▸ killed)

theorem product_depth (m : Marking ev) (C : Nat) (hyp : Rips.FourPoint (wordDistance m) C)
    (qc : ∀i,∃Q,IsQuasiconvex m (H i) Q) (vf : ∀i,FreeSub (H i)) (F : Family H) :
    ∀n : Nat,∃d : Nat,∀{K : (j:I)→Subgroup (H j)} {bad : (c:F.configs)→Finset (setwise G c.val)}
      (f : Filling F K bad),Deep m (fun c => (f.N c).toSubgroup) d → ProductsPreserved m F f n := by
  exact product_depth_of_quasiconvex m C hyp qc F

#print axioms product_depth
end WellNestedWordProblem.CubicalGeometry.Depth
