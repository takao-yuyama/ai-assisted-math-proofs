import WellNestedWordProblem.CubicalGeometry.DeepFillings
import WellNestedWordProblem.CubicalGeometry.CosetWindow
import WellNestedWordProblem.CubicalGeometry.TorsionQuotients

/-! Peripherally finite fillings of the deepest configurations. The
kernels can be made arbitrarily long in every peripheral, are
torsion-free there, and refine every prescribed finite cover of the
original incident subgroups. Their normal closure defines the ambient
quotient and every peripheral has finite image. -/
namespace WellNestedWordProblem.CubicalGeometry.Depth
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.Walls.CubicalCenter
attribute [local instance] Electric.Combing.toGroup
variable {G T I : Type} [GroupLaw G] {ev : T → G} [Fintype I]

theorem avoid {P : Type} [Group P] [Group.ResiduallyFinite P] (bad : Finset P) (outside : 1 ∉ bad) :
    ∃ N : FiniteIndexNormalSubgroup P, ∀ x ∈ bad, x ∉ N := by
  classical
  induction bad using Finset.induction_on with
  | empty => exact ⟨FiniteIndexNormalSubgroup.ofSubgroup ⊤,by simp⟩
  | insert x s fresh ih =>
    have nonone : x ≠ 1 := fun eq => outside (eq ▸ Finset.mem_insert_self x s)
    obtain ⟨M,hm⟩ := Group.exists_finiteIndexNormalSubgroup_notMem x nonone
    obtain ⟨N,hn⟩ := ih (fun mem => outside (Finset.mem_insert_of_mem mem))
    refine ⟨M ⊓ N,?_⟩
    intro y hy inside
    rcases Finset.mem_insert.mp hy with rfl|later
    · exact hm inside.1
    · exact hn y later inside.2

structure Filling {H : I → Subgroup G} [DecidableEq (Coset H)] (F : Family H)
    (K : ∀ i, Subgroup (H i)) (bad : ∀ c : F.configs, Finset (setwise G c.val)) where
  N : ∀ c : F.configs, FiniteIndexNormalSubgroup (setwise G c.val)
  away : ∀ (c : F.configs) x, x ∈ bad c → x ∉ N c
  torsionfree : ∀ (c : F.configs) x, x ∈ N c → IsOfFinOrder x → x = 1
  incident : ∀ (c : F.configs) (i : I) (r : G),
    Infinite (setwise G c.val ⊓ (H i).map (MulAut.conj r).toMonoidHom : Subgroup G) →
    ∀ n : setwise G c.val, n ∈ N c → ∃ k : H i, k ∈ K i ∧ k.val = r⁻¹*n.val*r

omit [Fintype I] in
theorem long_fillings (m : Marking ev) (C : Nat) (hyp : Rips.FourPoint (wordDistance m) C)
    (H : I → Subgroup G) [DecidableEq (Coset H)] (qc : ∀ i, ∃ Q, IsQuasiconvex m (H i) Q)
    (vf : ∀ i, FreeSub (H i)) (F : Family H) (K : ∀ i, Subgroup (H i)) [∀ i, (K i).FiniteIndex]
    (bad : ∀ c : F.configs, Finset (setwise G c.val)) (outside : ∀ c, 1 ∉ bad c) :
    Nonempty (Filling F K bad) := by
  classical
  have base (c : F.configs) : ∃ M : FiniteIndexNormalSubgroup (setwise G c.val),
      (∀ x ∈ bad c, x ∉ M) ∧ ∀ x ∈ M, IsOfFinOrder x → x = 1 := by
    have live : c.val.Nonempty := Finset.card_pos.mp ((F.maximal c.val c.property).1 ▸ F.positive)
    have free := (coset_peripheral_geometry m C hyp H qc vf c.val live).2
    obtain ⟨A,index,fr⟩ := (WellNestedWordProblem.FreeIndex.isVirtuallyFree_iff_exists_finiteIndex_and_isFreeGroup _).mp free
    let _ := WellNestedWordProblem.CubicalGeometry.Schreier.virtually_free_residually_finite A
    obtain ⟨M,avoid_⟩ := avoid (bad c) (outside c)
    obtain ⟨L,safe⟩ := free_normal A
    exact ⟨M ⊓ L,fun x hx mem => avoid_ x hx mem.1,fun x hx => safe x hx.2⟩
  choose pre miss safe using base
  choose N inside keep using fun c : F.configs =>
    filling_kernel H F.height c.val (F.maximal c.val c.property).1 K (pre c)
  exact ⟨⟨N,fun c x hx mem => miss c x hx (inside c mem),
    fun c x hx => safe c x (inside c hx),keep⟩⟩

variable {H : I → Subgroup G} [DecidableEq (Coset H)] {F : Family H} {K : ∀ i, Subgroup (H i)}
  {bad : ∀ c : F.configs, Finset (setwise G c.val)}

def Filling.relations (f : Filling F K bad) : Set G :=
  {g | ∃ (c : F.configs) (a : setwise G c.val), a ∈ f.N c ∧ a.val = g}

abbrev Filling.kernel (f : Filling F K bad) : Subgroup G := Subgroup.normalClosure f.relations

omit [Fintype I] in
theorem Filling.finite_peripheral (f : Filling F K bad) (c : F.configs) :
    Finite (((QuotientGroup.mk' f.kernel).comp (setwise G c.val).subtype).range) := by
  let π := (QuotientGroup.mk' f.kernel).comp (setwise G c.val).subtype
  have le : (f.N c).toSubgroup ≤ π.ker := by
    intro a ha
    apply (QuotientGroup.eq_one_iff a.val).mpr
    exact Subgroup.subset_normalClosure ⟨c,a,ha,rfl⟩
  have _ : π.ker.FiniteIndex := Subgroup.finiteIndex_of_le le
  exact (QuotientGroup.quotientKerEquivRange π).finite_iff.mp inferInstance

omit [Fintype I] in
theorem Filling.relations_incident (f : Filling F K bad) {g : G} (mem : g ∈ f.relations) :
    ∃ (i : I) (r : G) (a : H i), a ∈ K i ∧ r*a.val*r⁻¹ = g := by
  classical
  obtain ⟨c,n,hn,rfl⟩ := mem
  have live : c.val.Nonempty := Finset.card_pos.mp ((F.maximal c.val c.property).1 ▸ F.positive)
  obtain ⟨x,hx⟩ := live
  let P := (H x.label).map (MulAut.conj x.coset.out).toMonoidHom
  have sub : pointwise G c.val ≤ P := by
    rw [show P = MulAction.stabilizer G x from (coset_stabilizer H x).symm]
    exact fun _ hg => (mem_fixingSubgroup_iff G).mp hg x hx
  have _ := (F.maximal c.val c.property).2
  let emb := Subgroup.inclusion (le_inf (pointwise_le G c.val) sub)
  have large := Infinite.of_injective emb (Subgroup.inclusion_injective _)
  obtain ⟨a,ha,eq⟩ := f.incident c x.label x.coset.out large n hn
  exact ⟨x.label,x.coset.out,a,ha,by rw [eq]; group⟩

#print axioms long_fillings
#print axioms Filling.finite_peripheral
#print axioms Filling.relations_incident
end WellNestedWordProblem.CubicalGeometry.Depth
