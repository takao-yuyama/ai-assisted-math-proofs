import WellNestedWordProblem.CubicalGeometry.TaggedCosets
import WellNestedWordProblem.CubicalGeometry.IncidenceKernels
import WellNestedWordProblem.CubicalGeometry.CosetPeripheralGeometry

/-! Every infinite intersection with a deepest peripheral stabilizer
comes from a coset in its finite defining configuration. All requested
finite covers of those incident subgroups can therefore be imposed at
once, uniformly over every conjugate of the original subgroups. -/
namespace WellNestedWordProblem.CubicalGeometry.Depth
open scoped Pointwise
variable {G I : Type} [Group G]

theorem full_cosets {X : Type} [MulAction G X] [DecidableEq X] {h : Nat}
    (height : ∀ c : Finset X, Infinite (pointwise G c) → c.card ≤ h)
    (c : Finset X) (hc : c.card = h) (x : X)
    (large : Infinite (setwise G c ⊓ MulAction.stabilizer G x : Subgroup G)) : x ∈ c := by
  have single : setwise G {x} = MulAction.stabilizer G x := by
    ext g
    simp [setwise,MulAction.mem_stabilizer_iff]
  have live := infinite_union G c {x} (by rwa [single])
  have eq := Finset.eq_of_subset_of_card_le Finset.subset_union_left (hc ▸ height _ live)
  rw [eq]
  simp

theorem full_index {X : Type} [MulAction G X] [DecidableEq X] {h : Nat}
    (height : ∀ c : Finset X, Infinite (pointwise G c) → c.card ≤ h)
    (c : Finset X) (hc : c.card = h) (x : X)
    (large : Infinite (setwise G c ⊓ MulAction.stabilizer G x : Subgroup G)) :
    ((MulAction.stabilizer G x).subgroupOf (setwise G c)).FiniteIndex := by
  have member := full_cosets height c hc x large
  have _ := pointwise_finite_index G c
  apply Subgroup.finiteIndex_of_le (H := (pointwise G c).subgroupOf (setwise G c))
  exact fun _ hg => (mem_fixingSubgroup_iff G).mp hg x member

noncomputable def restrict (H : I → Subgroup G) [DecidableEq (Coset H)] (c : Finset (Coset H)) (a : c) :
    (pointwise G c).subgroupOf (setwise G c) →* H a.val.label where
  toFun x := ⟨a.val.coset.out⁻¹*x.val.val*a.val.coset.out,(fixed_cosets H c).mp x.property a⟩
  map_one' := Subtype.ext (by simp)
  map_mul' x y := Subtype.ext (by change _*(_*_)*_ = (_*_*_)*(_*_*_); group)

/-- A single normal finite-index filling subgroup of the peripheral works
for every conjugate of every incident subgroup, including conjugators
which differ from the chosen representative by an element of that group. -/
theorem filling_kernel (H : I → Subgroup G) [DecidableEq (Coset H)] {h : Nat}
    (height : ∀ c : Finset (Coset H), Infinite (pointwise G c) → c.card ≤ h)
    (c : Finset (Coset H)) (hc : c.card = h)
    (K : ∀ i, Subgroup (H i)) [∀ i, (K i).FiniteIndex]
    (pre : FiniteIndexNormalSubgroup (setwise G c)) :
    ∃ N : FiniteIndexNormalSubgroup (setwise G c), N ≤ pre ∧
      ∀ (i : I) (r : G), Infinite (setwise G c ⊓ (H i).map (MulAut.conj r).toMonoidHom : Subgroup G) →
      ∀ n : setwise G c, n ∈ N → ∃ k : H i, k ∈ K i ∧ k.val = r⁻¹*n.val*r := by
  classical
  let L := (pointwise G c).subgroupOf (setwise G c)
  let _ : L.FiniteIndex := pointwise_finite_index G c
  let D : Subgroup L := ⨅ a : c, (K a.val.label).normalCore.comap (restrict H c a)
  let _ : D.FiniteIndex := Subgroup.finiteIndex_iInf (fun _ => inferInstance)
  let up := D.map L.subtype
  let _ : up.FiniteIndex := ⟨by rw [show up=D.map L.subtype from rfl, Subgroup.index_map_subtype]
                                exact Nat.mul_ne_zero (Subgroup.FiniteIndex.index_ne_zero (H:=D)) (Subgroup.FiniteIndex.index_ne_zero (H:=L))⟩
  let N := FiniteIndexNormalSubgroup.ofSubgroup up.normalCore
  refine ⟨pre ⊓ N,inf_le_left,?_⟩
  intro i r large n hn
  let a := representative H i r
  have same : MulAction.stabilizer G a = (H i).map (MulAut.conj r).toMonoidHom := by
    ext g
    rw [MulAction.mem_stabilizer_iff,fixes_rep]
    constructor
    · intro mem
      exact ⟨_,mem,show r*(r⁻¹*g*r)*r⁻¹=g by group⟩
    · rintro ⟨z,hz,rfl⟩
      simpa [MulAut.conj_apply,mul_assoc] using hz
  have inside := full_cosets height c hc a (same ▸ large)
  obtain ⟨u,du,eu⟩ := up.normalCore_le hn.2
  change u.val = n at eu
  let b : c := ⟨a,inside⟩
  have v := Subgroup.mem_iInf.mp du b
  change restrict H c b u ∈ (K i).normalCore at v
  obtain ⟨z,rep⟩ := QuotientGroup.mk_out_eq_mul (s := H i) r
  let t : H i := restrict H c b u
  have eq : t.val = (r*z.val)⁻¹*n.val*(r*z.val) := by
    change (QuotientGroup.mk r : G ⧸ H i).out⁻¹*u.val.val*(QuotientGroup.mk r : G ⧸ H i).out = _
    rw [rep,eu]
  refine ⟨z*t*z⁻¹,(K i).normalCore_le ((inferInstance : (K i).normalCore.Normal).conj_mem t v z),?_⟩
  change z.val*t.val*z.val⁻¹=_
  rw [eq]
  group

#print axioms full_index
#print axioms filling_kernel
end WellNestedWordProblem.CubicalGeometry.Depth
