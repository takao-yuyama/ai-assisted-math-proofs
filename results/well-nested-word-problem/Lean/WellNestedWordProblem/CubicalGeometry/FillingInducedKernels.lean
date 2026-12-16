import WellNestedWordProblem.CubicalGeometry.OriginalCellKernels

/-! Restriction of a deep filling to each original subgroup. The
kernel is the normal closure inside that subgroup of the actual
peripheral kernels at its incident entries in the finite list of
maximal configurations. -/
namespace WellNestedWordProblem.CubicalGeometry.Depth
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.Walls.CubicalCenter
open WellNestedWordProblem.CubicalGeometry.Depth.FillingWords
attribute [local instance] Electric.Combing.toGroup
variable {G T I : Type} [GroupLaw G] [Fintype I] {ev:T→G} {H:I→Subgroup G} [DecidableEq (Coset H)]
variable {F:Family H} {K:(i:I)→Subgroup (H i)} {bad:(c:F.configs)→Finset (setwise G c.val)}

def Filling.cellRelations (f:Filling F K bad) (i:I) : Set (H i) :=
  {a | ∃(c:F.configs) (u:Coset H),u∈c.val ∧ u.label=i ∧ ∃n:setwise G c.val,n∈f.N c ∧ a.val=u.coset.out⁻¹*n.val*u.coset.out}

omit [Fintype I] in
theorem Filling.induced_le (f:Filling F K bad) (i:I) :
    Subgroup.normalClosure (f.cellRelations i)≤f.kernel.comap (H i).subtype := by
  apply Subgroup.normalClosure_le_normal
  rintro a ⟨c,u,_,_,n,hn,eq⟩
  change a.val∈f.kernel
  rw [eq]
  have p : n.val∈f.kernel := Subgroup.subset_normalClosure ⟨c,n,hn,rfl⟩
  simpa using (inferInstance : f.kernel.Normal).conj_mem n.val p u.coset.out⁻¹

omit [Fintype I] in
theorem Filling.induced_incident (f:Filling F K bad) (c:F.configs) (i:I) (r:G)
    (live:Infinite (setwise G c.val⊓(H i).map (MulAut.conj r).toMonoidHom : Subgroup G))
    (n:setwise G c.val) (hn:n∈f.N c) :
    ∃a:H i,a∈Subgroup.normalClosure (f.cellRelations i) ∧ a.val=r⁻¹*n.val*r := by
  classical
  obtain ⟨a,_,eq⟩ := f.incident c i r live n hn
  let u := representative H i r
  have same : MulAction.stabilizer G u=(H i).map (MulAut.conj r).toMonoidHom := by
    ext g
    rw [MulAction.mem_stabilizer_iff,fixes_rep]
    exact ⟨fun h => ⟨_,h,by simp [MulAut.conj_apply,mul_assoc]⟩,fun ⟨z,hz,e⟩ => by rw [←e]; simpa [MulAut.conj_apply,mul_assoc] using hz⟩
  have member := full_cosets F.height c.val (F.maximal c.val c.property).1 u (same ▸ live)
  obtain ⟨z,repr⟩ := QuotientGroup.mk_out_eq_mul (s:=H i) r
  have rep : u.coset.out=r*z.val := repr
  let t := z⁻¹*a*z
  have imposed : t∈f.cellRelations i := by
    refine ⟨c,u,member,rfl,n,hn,?_⟩
    change z.val⁻¹*a.val*z.val=_
    rw [rep,eq]
    group
  let A := Subgroup.normalClosure (f.cellRelations i)
  have inc : t∈A := Subgroup.subset_normalClosure imposed
  have ht := (inferInstance : A.Normal).conj_mem t inc z
  exact ⟨a,by simpa [t,mul_assoc] using ht,eq⟩

theorem induced_kernel_depth (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
    (qc:∀i,∃Q,IsQuasiconvex m (H i) Q) (F:Family H) :
    ∃d:Nat,∀{K:(i:I)→Subgroup (H i)} {bad:(c:F.configs)→Finset (setwise G c.val)} (f:Filling F K bad),
      Deep m (fun c=>(f.N c).toSubgroup) d →
      ∀i,f.kernel.comap (H i).subtype=Subgroup.normalClosure (f.cellRelations i) := by
  obtain ⟨d,safe⟩ := product_depth_of_quasiconvex m C hyp qc F 1
  refine ⟨d,?_⟩
  intro K bad f deep i
  let K' (i:I) := Subgroup.normalClosure (f.cellRelations i)
  let f' : Filling F K' bad := {N:=f.N, away:=f.away, torsionfree:=f.torsionfree, incident:=f.induced_incident}
  exact le_antisymm ((safe f' deep).cell_kernel i) (f.induced_le i)

#print axioms induced_kernel_depth
end WellNestedWordProblem.CubicalGeometry.Depth
