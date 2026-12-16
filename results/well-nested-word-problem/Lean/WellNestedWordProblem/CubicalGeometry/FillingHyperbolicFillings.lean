import WellNestedWordProblem.CubicalGeometry.FillingQuotientHyperbolic
import WellNestedWordProblem.CubicalGeometry.FillingSeparated

/-! The actual finite-index fillings of the deepest stabilizers can
simultaneously embed all peripheral quotients, preserve a prescribed
ball, and yield a group hyperbolic for an explicit finite generating
alphabet (the projected relative generators). -/
namespace WellNestedWordProblem.CubicalGeometry.Depth
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.Walls.CubicalCenter
attribute [local instance] Electric.Combing.toGroup
variable {G T I : Type} [GroupLaw G] {ev : T → G}

def HyperbolicMarkedQuotient (A : Subgroup G) [A.Normal] (δ : Nat) : Prop :=
  let _ : GroupLaw (G ⧸ A) := WNPlane.projectInstance
  ∃(U : Type) (value : U→G ⧸ A) (v : Marking value), Rips.FourPoint (wordDistance v) δ

theorem hyperbolic_fillings_from_covers [Fintype I] (m : Marking ev) (C : Nat) (hyp : Rips.FourPoint (wordDistance m) C)
    (H : I → Subgroup G) [DecidableEq (Coset H)] (qc : ∀ i, ∃ Q, IsQuasiconvex m (H i) Q)
    (covers : ∀ i, FiniteTorsionCovers (H i)) (F : Family H) :
    ∃ δ : Nat, ∀(K : ∀i,Subgroup (H i)) [∀i,(K i).FiniteIndex],
      ∀(avoid : ∀c : F.configs, Finset (setwise G c.val)), (∀c,1∉avoid c) → ∀L extra : Nat,
      ∃f : Filling F K avoid, FillingWords.Deep m (fun c => (f.N c).toSubgroup) extra ∧ HyperbolicMarkedQuotient f.kernel δ ∧ (∀c : F.configs,
        ((QuotientGroup.mk' f.kernel).comp (setwise G c.val).subtype).ker=(f.N c).toSubgroup) ∧
        Set.InjOn (QuotientGroup.mk' f.kernel) {g | m.norm.len g ≤ L} := by
  classical
  let P (c : F.configs) := setwise G c.val
  have existsQ (c) : ∃ Q, IsQuasiconvex m (P c) Q := by
    exact setwise_convex m C hyp H qc c.val
  choose q close using existsQ
  let Q := Finset.univ.sup q
  have uniform (i) : IsQuasiconvex m (P i) Q := by
    intro a h0 h1 j hj
    obtain ⟨v,hv,near⟩ := close i a h0 h1 j hj
    exact ⟨v,hv,near.trans (Finset.le_sup (f:=q) (Finset.mem_univ i))⟩
  obtain ⟨B,δ,fill⟩ := FillingWords.quotient_hyperbolic C Q hyp uniform (by
    intro c d g big
    obtain ⟨same,member⟩ := F.almost_malnormal c.val c.property d.val d.property g big
    exact ⟨Subtype.ext same.symm,member⟩)
  refine ⟨δ,?_⟩
  intro K _ avoid outside L extra
  obtain ⟨f,depth,per,ball⟩ := separated_fillings_from_covers m C hyp H qc covers F K avoid outside L (max B extra)
  let π := QuotientGroup.mk' f.kernel
  let _ : GroupLaw (G ⧸ f.kernel) := WNPlane.projectInstance
  let N (c : F.configs) := (f.N c).toSubgroup
  have ker : π.ker=Subgroup.normalClosure (FillingWords.relations P N) := by
    rw [QuotientGroup.ker_mk']
    apply congrArg Subgroup.normalClosure
    ext x
    exact ⟨fun ⟨c,h,mem,e⟩ => ⟨c,⟨h,mem⟩,e⟩,fun ⟨c,h,e⟩ => ⟨c,h.val,h.property,e⟩⟩
  let v := FillingWords.imageMarking m P π (QuotientGroup.mk'_surjective _) f.finite_peripheral
  exact ⟨f,depth.mono (Nat.le_max_right ..),⟨_,_,v,fill (fun c => (f.N c).isNormal') (depth.mono (Nat.le_max_left ..)) π ker v⟩,per,ball⟩

theorem hyperbolic_fillings_with_depth [Fintype I] (m : Marking ev) (C : Nat) (hyp : Rips.FourPoint (wordDistance m) C)
    (H : I → Subgroup G) [DecidableEq (Coset H)] (qc : ∀ i, ∃ Q, IsQuasiconvex m (H i) Q)
    (vf : ∀ i, FreeSub (H i)) (F : Family H) :
    ∃ δ : Nat, ∀(K : ∀i,Subgroup (H i)) [∀i,(K i).FiniteIndex],
      ∀(avoid : ∀c : F.configs, Finset (setwise G c.val)), (∀c,1∉avoid c) → ∀L extra : Nat,
      ∃f : Filling F K avoid, FillingWords.Deep m (fun c => (f.N c).toSubgroup) extra ∧ HyperbolicMarkedQuotient f.kernel δ ∧ (∀c : F.configs,
        ((QuotientGroup.mk' f.kernel).comp (setwise G c.val).subtype).ker=(f.N c).toSubgroup) ∧
        Set.InjOn (QuotientGroup.mk' f.kernel) {g | m.norm.len g ≤ L} := by
  exact hyperbolic_fillings_from_covers m C hyp H qc (fun i=>finite_covers_of_free (vf i)) F

theorem hyperbolic_fillings [Fintype I] (m : Marking ev) (C : Nat) (hyp : Rips.FourPoint (wordDistance m) C)
    (H : I → Subgroup G) [DecidableEq (Coset H)] (qc : ∀ i, ∃ Q, IsQuasiconvex m (H i) Q)
    (vf : ∀ i, FreeSub (H i)) (F : Family H) :
    ∃ δ : Nat, ∀(K : ∀i,Subgroup (H i)) [∀i,(K i).FiniteIndex],
      ∀(avoid : ∀c : F.configs, Finset (setwise G c.val)), (∀c,1∉avoid c) → ∀L : Nat,
      ∃f : Filling F K avoid, HyperbolicMarkedQuotient f.kernel δ ∧ (∀c : F.configs,
        ((QuotientGroup.mk' f.kernel).comp (setwise G c.val).subtype).ker=(f.N c).toSubgroup) ∧
        Set.InjOn (QuotientGroup.mk' f.kernel) {g | m.norm.len g ≤ L} := by
  obtain ⟨δ,fill⟩ := hyperbolic_fillings_with_depth m C hyp H qc vf F
  refine ⟨δ,?_⟩
  intro K _ avoid outside L
  obtain ⟨f,_,data⟩ := fill K avoid outside L 0
  exact ⟨f,data⟩

#print axioms hyperbolic_fillings_with_depth
#print axioms hyperbolic_fillings
end WellNestedWordProblem.CubicalGeometry.Depth
