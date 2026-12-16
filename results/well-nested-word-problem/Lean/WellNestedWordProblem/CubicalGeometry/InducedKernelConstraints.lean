import WellNestedWordProblem.CubicalGeometry.InducedPeripheralGroups

/-! Arbitrary finite-index constraints on all induced peripheral
kernels can be imposed simultaneously before the ambient filling.
They need not extend to finite covers of the original subgroup. -/
namespace WellNestedWordProblem.CubicalGeometry.Depth.Incidence
open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.Geometry
attribute [local instance] Electric.Combing.toGroup
variable {G I : Type} [GroupLaw G] [Fintype I] {H:I→Subgroup G} [DecidableEq (Coset H)] {F:Family H} {i:I}

omit [Fintype I] in
theorem range_index (a:Incidence F i) : a.into.range.FiniteIndex := by
  let c := a.1
  let u := a.2.val
  let D := (pointwise G c.val).subgroupOf (setwise G c.val)
  let _ : D.FiniteIndex := pointwise_finite_index G c.val
  apply Subgroup.finiteIndex_of_le (H:=D)
  intro n hn
  have z : a.repr⁻¹*n.val*a.repr∈H i := by
    have into := (fixed_cosets H c.val).mp hn u
    change a.repr⁻¹*n.val*a.repr∈H u.val.label at into
    exact (congrArg (fun j => a.repr⁻¹*n.val*a.repr∈H j) a.2.property).mp into
  let h : H i := ⟨_,z⟩
  have eval : a.repr*h.val*a.repr⁻¹=n.val := by change _*(_*_*_)*_=_; group
  let b : a.peripheral := ⟨h,by change a.repr*h.val*a.repr⁻¹∈setwise G c.val; rw [eval]; exact n.property⟩
  exact ⟨b,Subtype.ext eval⟩

omit [Fintype I] in
theorem imposed_index (a:Incidence F i) (U:Subgroup a.peripheral) [U.FiniteIndex] : (U.map a.into).FiniteIndex := by
  let _ := range_index a
  exact ⟨by rw [U.index_map_of_injective a.into_injective]; exact Nat.mul_ne_zero Subgroup.FiniteIndex.index_ne_zero Subgroup.FiniteIndex.index_ne_zero⟩

variable {K:(i:I)→Subgroup (H i)} {bad:(c:F.configs)→Finset (setwise G c.val)}

theorem simultaneous (f:Filling F K bad) (U:(i:I)→(a:Incidence F i)→Subgroup a.peripheral)
    [∀i a,(U i a).FiniteIndex] :
    ∃f' : Filling F K bad,(∀c,(f'.N c).toSubgroup≤(f.N c).toSubgroup) ∧ ∀i (a:Incidence F i),a.kernel f'≤U i a := by
  classical
  let at_ (c:F.configs) (u:c.val) : Incidence F u.val.label := ⟨c,⟨u,rfl⟩⟩
  let cap (c:F.configs) : Subgroup (setwise G c.val) := ⨅u:c.val,(U u.val.label (at_ c u)).map (at_ c u).into
  have idx (c:F.configs) : (cap c).FiniteIndex := Subgroup.finiteIndex_iInf (fun u=>imposed_index (at_ c u) _)
  let reg (c:F.configs) := FiniteIndexNormalSubgroup.ofSubgroup (cap c).normalCore
  let N (c:F.configs) := f.N c⊓reg c
  have le (c:F.configs) : (N c).toSubgroup≤(f.N c).toSubgroup := inf_le_left
  let smaller : Filling F K bad := {
    N := N
    away := fun c x hx mem=>f.away c x hx (le c mem)
    torsionfree := fun c x hx=>f.torsionfree c x (le c hx)
    incident := fun c i r large n mem=>f.incident c i r large n (le c mem)}
  refine ⟨smaller,le,?_⟩
  intro j a
  obtain ⟨c,⟨u,lab⟩⟩ := a
  subst j
  let a := at_ c u
  intro z hz
  change a.into z∈(N c).toSubgroup at hz
  have inside : a.into z∈cap c := (cap c).normalCore_le hz.2
  obtain ⟨y,hy,eq⟩ := Subgroup.mem_iInf.mp inside u
  exact a.into_injective eq ▸ hy

#print axioms simultaneous
end WellNestedWordProblem.CubicalGeometry.Depth.Incidence
