import WellNestedWordProblem.MalnormalSpecialQuotients.Height
import WellNestedWordProblem.CubicalGeometry.PeripheralTransport

/-! Almost malnormality is the height-at-most-one case. The
statement applies to distinct labelled conjugates and retains the
conclusion for each group individually by taking a singleton family. -/
namespace WellNestedWordProblem.CubicalGeometry.Depth.FillingWords
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Quasiconvex
attribute [local instance] Electric.Combing.toGroup

section Algebra
variable {G J:Type} [Group G] (H:J→Subgroup G) [DecidableEq (Coset H)]

theorem almost_iff_height_one :
    (∀i j (r:G),Infinite (H i⊓(H j).map (MulAut.conj r).toMonoidHom : Subgroup G) → i=j ∧ r∈H i) ↔
    ∀s:Finset (Coset H),Infinite (pointwise G s) → s.card≤1 := by
  classical
  constructor
  · intro am s live
    by_contra! many
    obtain ⟨a,ha,b,hb,diff⟩:=Finset.one_lt_card.mp many
    let D:=MulAction.stabilizer G a⊓MulAction.stabilizer G b
    let _ : Finite D:=cosets_almost_malnormal H am a b diff
    have sub : pointwise G s≤D:=by
      intro g hg
      exact ⟨(mem_fixingSubgroup_iff G).mp hg a ha,(mem_fixingSubgroup_iff G).mp hg b hb⟩
    exact @not_finite _ live (Finite.of_injective (Subgroup.inclusion sub) (Subgroup.inclusion_injective _))
  · intro height i j r live
    let a:=representative H i 1
    let b:=representative H j r
    let s:Finset (Coset H):={a,b}
    let D:=H i⊓(H j).map (MulAut.conj r).toMonoidHom
    have sub : D≤pointwise G s := by
      intro g hg
      apply (mem_fixingSubgroup_iff G).mpr
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl|hx
      · apply (fixes_rep ..).mpr; simpa using hg.1
      · obtain rfl := Finset.mem_singleton.mp hx
        obtain ⟨h,mem,eq⟩:=hg.2
        apply (fixes_rep ..).mpr
        rw [←eq]
        simpa [MulAut.conj_apply,mul_assoc] using mem
    have big:=height s (Infinite.of_injective (Subgroup.inclusion sub) (Subgroup.inclusion_injective _))
    have same:a=b:=by
      by_contra ne
      have pair:s.card=2:=Finset.card_pair ne
      omega
    have lab:i=j:=congrArg Coset.label same
    subst j
    have eq: (QuotientGroup.mk 1 : G⧸H i)=QuotientGroup.mk r:=coset_mk_inj H i same
    exact ⟨rfl,by simpa using QuotientGroup.eq.mp eq⟩
end Algebra

variable {G T J I : Type} [GroupLaw G] {ev:T→G} {m:Marking ev} {P:I→Subgroup G} {H:J→Subgroup G}
theorem almost_malnormal_images [Fintype I] [Fintype J] (C Q S:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
    (qc:∀i,IsQuasiconvex m (P i) Q) (qh:∀j,IsQuasiconvex m (H j) S)
    (am:∀i j (r:G),Infinite (P i⊓(P j).map (MulAut.conj r).toMonoidHom:Subgroup G) → i=j ∧ r∈P i)
    (apart:∀i j (r:G),Infinite (H i⊓(H j).map (MulAut.conj r).toMonoidHom : Subgroup G) → i=j ∧ r∈H i) :
    ∃d:Nat,∀{A:Type} [GroupLaw A] {N:(i:I)→Subgroup (P i)},(∀i,(N i).Normal) → Deep m N d →
      ∀(π:G→*A),Function.Surjective π → π.ker=Subgroup.normalClosure (relations P N) →
        (∀i,Finite ((π.comp (P i).subtype).range)) → (∀j,Compatible P N (H j)) →
        ∀i j (r:A),Infinite ((H i).map π⊓((H j).map π).map (MulAut.conj r).toMonoidHom:Subgroup A) →
          i=j ∧ r∈(H i).map π := by
  classical
  obtain ⟨d,cut⟩:=height_nonincrease C Q S hyp qc qh am
  refine ⟨d,?_⟩
  intro A _ N normal deep π onto ker fin ok
  apply (almost_iff_height_one (fun i=>(H i).map π)).mpr
  intro c live
  obtain ⟨_,s,_,card,many⟩:=cut normal deep π onto ker fin ok c live
  let _:=many
  exact card.trans ((almost_iff_height_one H).mp apart s (Infinite.of_surjective (π.subgroupMap _) (π.subgroupMap_surjective _)))

#print axioms almost_malnormal_images
end WellNestedWordProblem.CubicalGeometry.Depth.FillingWords

