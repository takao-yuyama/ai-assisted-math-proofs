import WellNestedWordProblem.CubicalGeometry.InducedFixedPresentations
import WellNestedWordProblem.CubicalGeometry.InducedPeripheralGeometry
import WellNestedWordProblem.CubicalGeometry.QuotientFamilyGeometry

/-! Local hypotheses in the group-only height induction. The finite
peripheral thresholds depend on the quasiconvex family, before the
normal kernels to be filled are chosen. -/
namespace WellNestedWordProblem.CubicalGeometry.Depth
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.Walls.CubicalCenter WellNestedWordProblem.CubicalGeometry.Depth.FillingWords
attribute [local instance] Electric.Combing.toGroup

abbrev GroupProperty := (A:Type)→Group A→Prop

structure LocalFillingClass (P:GroupProperty) : Prop where
  covers : ∀{A:Type} [s:Group A],P A s → FiniteTorsionCovers A
  transport : ∀{A B:Type} [s:Group A] [t:Group B],(A≃*B) → P A s → P B t
  fill : ∀{A T J:Type} [GroupLaw A] [Fintype J] {ev:T→A} (m:Marking ev) (C:Nat),
    Rips.FourPoint (wordDistance m) C → ∀(H:Subgroup A), (∃Q,IsQuasiconvex m H Q) → P H H.toGroup →
    ∀(D:J→Subgroup H), (∀j,∃Q,IsQuasiconvex m ((D j).map H.subtype) Q) →
    (∀j k (h:H),Infinite (D j⊓(D k).map (MulAut.conj h).toMonoidHom : Subgroup H) → j=k ∧ h∈D j) →
    ∃U:(j:J)→FiniteIndexNormalSubgroup (D j),∀N:(j:J)→Subgroup (D j),
      (∀j,(N j).Normal) → (∀j,(N j).FiniteIndex) → (∀j,N j≤(U j).toSubgroup) →
      P (H⧸Subgroup.normalClosure (⋃j,((N j).map (D j).subtype : Set H))) inferInstance

variable {G T I:Type} [GroupLaw G] [Fintype I] {ev:T→G} {H:I→Subgroup G} [DecidableEq (Coset H)]

theorem class_filling {P:GroupProperty} (cls:LocalFillingClass P) (m:Marking ev) (C:Nat)
    (hyp:Rips.FourPoint (wordDistance m) C) (qc:∀i,∃Q,IsQuasiconvex m (H i) Q)
    (good:∀i,P (H i) (H i).toGroup) (F:Family H) (K:(i:I)→Subgroup (H i)) [∀i,(K i).FiniteIndex]
    (bad:(c:F.configs)→Finset (setwise G c.val)) (avoid:∀c,1∉bad c) (L extra:Nat):
    ∃f:Filling F K bad,Deep m (fun c=>(f.N c).toSubgroup) extra ∧ StrictDrop F f ∧
      Set.InjOn (QuotientGroup.mk' f.kernel) {g | m.norm.len g≤L} ∧
      ∀i,P ((H i).map (QuotientGroup.mk' f.kernel)) ((H i).map (QuotientGroup.mk' f.kernel)).toGroup:=by
  classical
  obtain ⟨S,am,allFill⟩:=Incidence.cofinal_fixed_presentations m C hyp qc (fun i=>cls.covers (good i)) F
  have choices (i:I):=cls.fill m C hyp (H i) (qc i) (good i) (fun a:S i=>a.val.peripheral)
    (fun a=>Incidence.ambient_quasiconvex m C hyp qc a.val) (fun a b h live=>by
      obtain ⟨eq,mem⟩:=am i a.val a.property b.val b.property h live
      exact ⟨Subtype.ext eq,mem⟩)
  choose U closed using choices
  letI (i:I) (a:S i) : (U i a).toSubgroup.FiniteIndex:=(U i a).isFiniteIndex'
  obtain ⟨f,deep,drop,below,_,inj,presentations⟩:=allFill (fun i a=>(U i a).toSubgroup) K bad avoid L extra
  refine ⟨f,deep,drop,inj,?_⟩
  intro i
  obtain ⟨e⟩:=presentations i
  exact cls.transport e (closed i (fun a=>a.val.kernel f) (fun _=>inferInstance) (fun _=>inferInstance) (below i))

#print axioms class_filling
end WellNestedWordProblem.CubicalGeometry.Depth
