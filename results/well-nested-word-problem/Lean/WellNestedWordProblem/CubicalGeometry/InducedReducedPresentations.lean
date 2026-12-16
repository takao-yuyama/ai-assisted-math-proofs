import WellNestedWordProblem.CubicalGeometry.InducedPeripheralMalnormal

/-! Removing conjugate repetitions does not change the normal
closure of the induced relators. The remaining finite family is
almost malnormal and gives the actual image of the subgroup. -/
namespace WellNestedWordProblem.CubicalGeometry.Depth.Incidence
open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.Geometry
attribute [local instance] Electric.Combing.toGroup
variable {G I : Type} [GroupLaw G] [Fintype I] {H:I→Subgroup G} [DecidableEq (Coset H)] {F:Family H}
variable {K:(i:I)→Subgroup (H i)} {bad:(c:F.configs)→Finset (setwise G c.val)} {i:I}

theorem kernel_image (f:Filling F K bad) (a:Incidence F i)
    (exact_ : ((QuotientGroup.mk' f.kernel).comp (setwise G a.1.val).subtype).ker=(f.N a.1).toSubgroup) :
    (a.kernel f).map a.peripheral.subtype=a.peripheral⊓f.kernel.comap (H i).subtype := by
  let π := QuotientGroup.mk' f.kernel
  ext z
  constructor
  · rintro ⟨s,hs,rfl⟩
    refine ⟨s.property,?_⟩
    have row : a.into s∈(f.N a.1).toSubgroup := hs
    rw [←exact_] at row
    have eq : π (a.repr*s.val.val*a.repr⁻¹)=1 := row
    rw [map_mul,map_mul,map_inv] at eq
    have one := congrArg (fun y => (π a.repr)⁻¹*y*π a.repr) eq
    change s.val.val∈f.kernel
    exact (QuotientGroup.eq_one_iff s.val.val).mp (by change π s.val.val=1; simpa only [inv_mul_cancel_left,mul_one,inv_mul_cancel_right,inv_mul_cancel,mul_assoc,one_mul] using one)
  · rintro ⟨hz,inKer⟩
    let s:a.peripheral := ⟨z,hz⟩
    refine ⟨s,?_,rfl⟩
    change a.into s∈(f.N a.1).toSubgroup
    rw [←exact_]
    change π (a.repr*z.val*a.repr⁻¹)=1
    have zero : π z.val=1 := (QuotientGroup.eq_one_iff z.val).mpr inKer
    rw [map_mul,map_mul,map_inv,zero,mul_one,mul_inv_cancel]

theorem reduced_closure (f:Filling F K bad) (i:I)
    (exact_ : ∀c:F.configs,((QuotientGroup.mk' f.kernel).comp (setwise G c.val).subtype).ker=(f.N c).toSubgroup)
    (S:Finset (Incidence F i)) (covers : ∀a:Incidence F i,∃b∈S,∃h:H i,a.tag=h • b.tag) :
    Subgroup.normalClosure (f.cellRelations i)=
      Subgroup.normalClosure (⋃a:S,((a.val.kernel f).map a.val.peripheral.subtype : Set (H i))) := by
  classical
  let B := f.kernel.comap (H i).subtype
  let U := ⋃a:S,((a.val.kernel f).map a.val.peripheral.subtype : Set (H i))
  rw [imposed]
  apply le_antisymm
  · apply Subgroup.normalClosure_le_normal
    intro x hx
    obtain ⟨a,ha⟩ := Set.mem_iUnion.mp hx
    obtain ⟨b,hb,g,hit⟩ := covers a
    rw [kernel_image f a (exact_ _)] at ha
    have eq : a.peripheral=b.peripheral.map (MulAut.conj g).toMonoidHom := by
      rw [←stabilizer a,hit,MulAction.stabilizer_smul_eq_stabilizer_map_conj,stabilizer]
    obtain ⟨y,hy,ey⟩ := (eq ▸ ha.1 : x∈b.peripheral.map (MulAut.conj g).toMonoidHom)
    have xy : g⁻¹*x*g=y := by rw [←ey]; simp [MulAut.conj_apply,mul_assoc]
    have yker : y∈B := by
      rw [←xy]
      simpa using (inferInstance : B.Normal).conj_mem x ha.2 g⁻¹
    have included : y∈U := by
      refine Set.mem_iUnion.mpr ⟨⟨b,hb⟩,?_⟩
      rw [kernel_image f b (exact_ _)]
      exact ⟨hy,yker⟩
    exact ey ▸ (inferInstance : (Subgroup.normalClosure U).Normal).conj_mem y (Subgroup.subset_normalClosure included) g
  · apply Subgroup.normalClosure_le_normal
    intro x hx
    obtain ⟨a,ha⟩ := Set.mem_iUnion.mp hx
    exact Subgroup.subset_normalClosure (Set.mem_iUnion.mpr ⟨a.val,ha⟩)

theorem reduced_presentation (f:Filling F K bad) (i:I)
    (exact_ : ∀c:F.configs,((QuotientGroup.mk' f.kernel).comp (setwise G c.val).subtype).ker=(f.N c).toSubgroup)
    (ker : f.kernel.comap (H i).subtype=Subgroup.normalClosure (f.cellRelations i)) :
    ∃S:Finset (Incidence F i),
      (∀a∈S,∀b∈S,∀h:H i,Infinite (a.peripheral⊓b.peripheral.map (MulAut.conj h).toMonoidHom : Subgroup (H i)) → a=b ∧ h∈a.peripheral) ∧
      Nonempty ((H i⧸Subgroup.normalClosure (⋃a:S,((a.val.kernel f).map a.val.peripheral.subtype : Set (H i)))) ≃*
        (H i).map (QuotientGroup.mk' f.kernel)) := by
  classical
  obtain ⟨S,covers,am⟩ := finite_reduced F i
  obtain ⟨e⟩ := f.cell_quotient i ker
  have eq := (reduced_closure f i exact_ S covers).symm.trans (congrArg Subgroup.normalClosure (imposed f i))
  exact ⟨S,am,⟨(QuotientGroup.quotientMulEquivOfEq eq).trans e⟩⟩

#print axioms reduced_presentation
end WellNestedWordProblem.CubicalGeometry.Depth.Incidence
