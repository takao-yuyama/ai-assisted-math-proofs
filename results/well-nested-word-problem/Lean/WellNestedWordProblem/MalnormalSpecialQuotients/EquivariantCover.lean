import WellNestedWordProblem.CubicalGeometry.FiniteTorsionCovers
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! Equivariant peripheral fillings of a normal finite-index cover
extend to fillings of the ambient group. Only one conjugator per
coset is needed in the presentation of the filled cover. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.Cover
open WellNestedWordProblem.CubicalGeometry.Depth
variable {G:Type} [Group G] (B:Subgroup G) [B.Normal]

def induced (R:Set G) : Set B :=
  {b | ∃(q:G⧸B) (r:G),r∈R ∧ b.val=q.out⁻¹*r*q.out}

theorem normal_closure (R:Set G) (inside:R⊆B) :
    (Subgroup.normalClosure (induced B R)).map B.subtype=Subgroup.normalClosure R := by
  let K:=Subgroup.normalClosure (induced B R)
  let L:=Subgroup.normalClosure R
  apply le_antisymm
  · apply (Subgroup.map_le_iff_le_comap).mpr
    apply Subgroup.normalClosure_le_normal
    rintro b ⟨q,r,hr,eq⟩
    change b.val∈L
    rw [eq]
    simpa using (inferInstance:L.Normal).conj_mem r (Subgroup.subset_normalClosure hr) q.out⁻¹
  · apply (Subgroup.closure_le _).mpr
    intro z hz
    obtain ⟨r,hr,hit⟩:=Group.mem_conjugatesOfSet_iff.mp hz
    obtain ⟨g,rfl⟩:=isConj_iff.mp hit
    let q:G⧸B:=QuotientGroup.mk g⁻¹
    obtain ⟨b,eq⟩:=QuotientGroup.mk_out_eq_mul (s:=B) g⁻¹
    have eq' : q.out=g⁻¹*b.val := eq
    let u:B:=⟨q.out⁻¹*r*q.out,by simpa using (inferInstance:B.Normal).conj_mem r (inside hr) q.out⁻¹⟩
    have mem : u∈K := Subgroup.subset_normalClosure ⟨q,r,hr,rfl⟩
    refine ⟨b*u*b⁻¹,(inferInstance:K.Normal).conj_mem u mem b,?_⟩
    change b.val*(q.out⁻¹*r*q.out)*b.val⁻¹=g*r*g⁻¹
    rw [eq']
    group

theorem kernel (R:Set G) (inside:R⊆B) :
    (Subgroup.normalClosure R).comap B.subtype=Subgroup.normalClosure (induced B R) := by
  rw [←normal_closure B R inside]
  exact Subgroup.comap_map_eq_self_of_injective B.subtype_injective _

theorem filled_cover (R:Set G) (inside:R⊆B) :
    let π:=QuotientGroup.mk' (Subgroup.normalClosure R)
    Nonempty ((B⧸Subgroup.normalClosure (induced B R)) ≃* B.map π) := by
  let π:=QuotientGroup.mk' (Subgroup.normalClosure R)
  let ρ:=π.subgroupMap B
  have eq : ρ.ker=Subgroup.normalClosure (induced B R) := by
    rw [←kernel B R inside]
    ext b
    exact (show (ρ b=1) ↔ b.val∈Subgroup.normalClosure R from Subtype.ext_iff.trans (QuotientGroup.eq_one_iff b.val))
  exact ⟨(QuotientGroup.quotientMulEquivOfEq eq.symm).trans (QuotientGroup.quotientKerEquivOfSurjective ρ (π.subgroupMap_surjective B))⟩

theorem transfer [B.FiniteIndex] (R:Set G) (inside:R⊆B)
    (special_cover:FiniteTorsionCovers (B⧸Subgroup.normalClosure (induced B R))) :
    FiniteTorsionCovers (G⧸Subgroup.normalClosure R) := by
  obtain ⟨e⟩:=filled_cover B R inside
  let π:=QuotientGroup.mk' (Subgroup.normalClosure R)
  let _ : (B.map π).FiniteIndex := Subgroup.FiniteIndex.map_of_surjective (H:=B) (QuotientGroup.mk'_surjective _)
  exact FiniteTorsionCovers.finite_extension (B.map π) (FiniteTorsionCovers.pullback e.symm.toMonoidHom e.symm.injective special_cover)

#print axioms transfer
end WellNestedWordProblem.MalnormalSpecialQuotients.Cover

