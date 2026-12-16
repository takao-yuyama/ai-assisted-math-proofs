import WellNestedWordProblem.CubicalGeometry.InducedCofinalPresentations

/-! Choose once and for all the almost malnormal peripheral families
in the local groups. Every subsequent choice of finite-index subgroups
in these fixed peripherals is met by one ambient filling whose images
have exactly the specified induced quotient presentations. -/
namespace WellNestedWordProblem.CubicalGeometry.Depth.Incidence
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.Walls.CubicalCenter
open WellNestedWordProblem.CubicalGeometry.Depth.FillingWords
attribute [local instance] Electric.Combing.toGroup
variable {G T I : Type} [GroupLaw G] [Fintype I] {ev:T→G} {H:I→Subgroup G} [DecidableEq (Coset H)]

theorem cofinal_fixed_presentations (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
    (qc:∀i,∃Q,IsQuasiconvex m (H i) Q) (covers:∀i,FiniteTorsionCovers (H i)) (F:Family H) :
    ∃S:(i:I)→Finset (Incidence F i),
      (∀i,∀a∈S i,∀b∈S i,∀h:H i,Infinite (a.peripheral⊓b.peripheral.map (MulAut.conj h).toMonoidHom : Subgroup (H i)) →
        a=b ∧ h∈a.peripheral) ∧
      ∀(U:(i:I)→(a:S i)→Subgroup a.val.peripheral) [∀i a,(U i a).FiniteIndex]
        (K:(i:I)→Subgroup (H i)) [∀i,(K i).FiniteIndex]
        (bad:(c:F.configs)→Finset (setwise G c.val)), (∀c,1∉bad c) → ∀L extra:Nat,
      ∃f:Filling F K bad,Deep m (fun c=>(f.N c).toSubgroup) extra ∧ StrictDrop F f ∧
        (∀i (a:S i),a.val.kernel f≤U i a) ∧
        (∀c:F.configs,((QuotientGroup.mk' f.kernel).comp (setwise G c.val).subtype).ker=(f.N c).toSubgroup) ∧
        Set.InjOn (QuotientGroup.mk' f.kernel) {g | m.norm.len g≤L} ∧
        ∀i,Nonempty ((H i⧸Subgroup.normalClosure (⋃a:S i,((a.val.kernel f).map a.val.peripheral.subtype : Set (H i)))) ≃*
          (H i).map (QuotientGroup.mk' f.kernel)) := by
  classical
  choose S represents malnormal using finite_reduced F
  refine ⟨S,malnormal,?_⟩
  intro U finiteU K _ bad avoid L extra
  let V (i:I) (a:Incidence F i) : Subgroup a.peripheral := if h:a∈S i then U i ⟨a,h⟩ else ⊤
  letI (i:I) (a:Incidence F i) : (V i a).FiniteIndex := by
    by_cases h:a∈S i
    · simpa [V,h] using finiteU i ⟨a,h⟩
    · simp only [V,dite_eq_right h]; infer_instance
  obtain ⟨d,ker⟩ := induced_kernel_depth m C hyp qc F
  obtain ⟨f,deep,drop,small,per,ball,_⟩ :=
    refined_presentations m C hyp qc covers F K bad avoid V L (max extra d)
  refine ⟨f,deep.mono (Nat.le_max_left ..),drop,?_,per,ball,?_⟩
  · intro i a
    simpa [V,a.property] using small i a.val
  · intro i
    obtain ⟨e⟩ := f.cell_quotient i (ker f (deep.mono (Nat.le_max_right ..)) i)
    have eq := (reduced_closure f i per (S i) (represents i)).symm.trans (congrArg Subgroup.normalClosure (imposed f i))
    exact ⟨(QuotientGroup.quotientMulEquivOfEq eq).trans e⟩

#print axioms cofinal_fixed_presentations
end WellNestedWordProblem.CubicalGeometry.Depth.Incidence

