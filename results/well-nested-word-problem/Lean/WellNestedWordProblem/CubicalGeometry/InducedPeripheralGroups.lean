import WellNestedWordProblem.CubicalGeometry.FillingInducedKernels

/-! Explicit peripheral groups on restriction to an original cell
subgroup. Each is an intersection with a conjugate of a deepest
peripheral, and its filling kernel is the inverse image of the
original peripheral filling kernel. -/
namespace WellNestedWordProblem.CubicalGeometry.Depth
open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.Geometry
attribute [local instance] Electric.Combing.toGroup
variable {G I : Type} [GroupLaw G] [Fintype I] {H:I→Subgroup G} [DecidableEq (Coset H)] {F : Family H}

abbrev Incidence (F : Family H) (i:I) := (c:F.configs) × {u:c.val // u.val.label=i}

namespace Incidence
variable {i:I}
noncomputable def repr (a : Incidence F i) : G := a.2.val.val.coset.out

def peripheral (a : Incidence F i) : Subgroup (H i) where
  carrier := {z | a.repr*z.val*a.repr⁻¹∈setwise G a.1.val}
  one_mem' := by simp
  mul_mem' {x y} hx hy := by
    change _∈setwise G a.1.val
    simpa [mul_assoc] using (setwise G a.1.val).mul_mem hx hy
  inv_mem' {x} hx := by
    change _∈setwise G a.1.val
    simpa [mul_assoc] using (setwise G a.1.val).inv_mem hx

noncomputable def into (a : Incidence F i) : a.peripheral →* setwise G a.1.val where
  toFun x := ⟨a.repr*x.val.val*a.repr⁻¹,x.property⟩
  map_one' := Subtype.ext (by simp)
  map_mul' x y := Subtype.ext (by change _*(_*_)*_ = (_*_*_)*(_*_*_); group)

omit [Fintype I] in
theorem into_injective (a : Incidence F i) : Function.Injective a.into := by
  intro x y eq
  have h := congrArg Subtype.val eq
  change a.repr*x.val.val*a.repr⁻¹=a.repr*y.val.val*a.repr⁻¹ at h
  exact Subtype.ext (Subtype.ext (mul_left_cancel (mul_right_cancel h)))

variable {K:(i:I)→Subgroup (H i)} {bad:(c:F.configs)→Finset (setwise G c.val)}

noncomputable def kernel (a : Incidence F i) (f:Filling F K bad) : Subgroup a.peripheral :=
  (f.N a.1).toSubgroup.comap a.into

instance kernel_normal (a : Incidence F i) (f:Filling F K bad) : (a.kernel f).Normal := by
  exact (f.N a.1).isNormal'.comap a.into

instance kernel_finite_index (a : Incidence F i) (f:Filling F K bad) : (a.kernel f).FiniteIndex := by
  let _ := (f.N a.1).isFiniteIndex'
  dsimp [kernel]
  infer_instance

theorem imposed (f:Filling F K bad) (i:I) :
    f.cellRelations i=⋃a : Incidence F i,((a.kernel f).map a.peripheral.subtype : Set (H i)) := by
  ext h
  constructor
  · rintro ⟨c,u,hu,label,n,hn,eq⟩
    let a : Incidence F i := ⟨c,⟨⟨u,hu⟩,label⟩⟩
    have val : a.repr*h.val*a.repr⁻¹=n.val := by change u.coset.out*h.val*u.coset.out⁻¹=_; rw [eq]; group
    let z : a.peripheral := ⟨h,by change a.repr*h.val*a.repr⁻¹∈setwise G c.val; rw [val]; exact n.property⟩
    have img : a.into z=n := Subtype.ext val
    exact Set.mem_iUnion.mpr ⟨a,z,show a.into z∈f.N c from img ▸ hn,rfl⟩
  · intro mem
    obtain ⟨a,z,hz,rfl⟩ := Set.mem_iUnion.mp mem
    exact ⟨a.1,a.2.val.val,a.2.val.property,a.2.property,a.into z,hz,
      by change z.val.val=a.repr⁻¹*(a.repr*z.val.val*a.repr⁻¹)*a.repr; group⟩

end Incidence

variable {K:(i:I)→Subgroup (H i)} {bad:(c:F.configs)→Finset (setwise G c.val)}

theorem Filling.cell_quotient (f:Filling F K bad) (i:I)
    (ker : f.kernel.comap (H i).subtype=Subgroup.normalClosure (f.cellRelations i)) :
    Nonempty ((H i⧸Subgroup.normalClosure (⋃a:Incidence F i,((a.kernel f).map a.peripheral.subtype : Set (H i)))) ≃*
      (H i).map (QuotientGroup.mk' f.kernel)) := by
  let ρ := (QuotientGroup.mk' f.kernel).comp (H i).subtype
  have same : ρ.ker=f.kernel.comap (H i).subtype := by ext z; exact QuotientGroup.eq_one_iff z.val
  have target : ρ.range=(H i).map (QuotientGroup.mk' f.kernel) := by
    ext z; exact ⟨fun ⟨s,h⟩=>⟨s.val,s.property,h⟩,fun ⟨s,hs,h⟩=>⟨⟨s,hs⟩,h⟩⟩
  have e := QuotientGroup.quotientMulEquivOfEq ((congrArg Subgroup.normalClosure (Incidence.imposed f i).symm).trans (ker.symm.trans same.symm))
  exact ⟨(e.trans (QuotientGroup.quotientKerEquivRange ρ)).trans (MulEquiv.subgroupCongr target)⟩

#print axioms Filling.cell_quotient
end WellNestedWordProblem.CubicalGeometry.Depth
