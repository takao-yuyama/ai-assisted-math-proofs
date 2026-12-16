import WellNestedWordProblem.CubicalGeometry.FiniteFixedCell
import WellNestedWordProblem.CubicalGeometry.VertexQuotients

/-! The stabilizer of any finite cube has a finite permutation action
on its vertices. Restricting to the stabilizer of a vertex proves the
whole cell stabilizer virtually free, and supplies actual finite
quotients for all prescribed incident finitely generated subgroups. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter
open MullerSchupp.GroupComparisons (GroupLaw)
open Classical
open WellNestedWordProblem.Geometry.Quasiconvex
attribute [local instance] Electric.Combing.toGroup
variable {G:Type} [GroupLaw G] {seeds:List (Set G)}

def stabilizer (c:Finset (Orientation seeds)) : Subgroup G where
  carrier := {g|∀v:Orientation seeds,translateChoice g v∈c ↔ v∈c}
  one_mem' := by simp
  mul_mem' {g h} l r v := by rw [←translateChoice_mul]; exact (l _).trans (r _)
  inv_mem' {g} l v := by have eq := l (translateChoice g⁻¹ v); rw [translateChoice_mul,mul_inv_cancel,translateChoice_one] at eq; exact eq.symm

def permute (c:Finset (Orientation seeds)) : stabilizer c→*Equiv.Perm c where
  toFun g := {
    toFun := fun v=>⟨translateChoice g.val v.val,(g.property _).mpr v.property⟩
    invFun := fun v=>⟨translateChoice g.val⁻¹ v.val,((stabilizer c).inv_mem g.property _).mpr v.property⟩
    left_inv := fun x=>Subtype.ext (by simp [translateChoice_mul])
    right_inv := fun x=>Subtype.ext (by simp [translateChoice_mul]) }
  map_one' := Equiv.ext (fun x=>Subtype.ext (translateChoice_one _))
  map_mul' g h := Equiv.ext (fun x=>Subtype.ext (translateChoice_mul g.val h.val _).symm)

theorem stabilizer_free (c:Finset (Orientation seeds)) (v:Orientation seeds) (mem:v∈c)
    (free:FreeSub (orientationStabilizer v)) : FreeSub (stabilizer c) := by
  classical
  let L := (orientationStabilizer v).subgroupOf (stabilizer c)
  let fixed := (MulAction.stabilizer (Equiv.Perm c) (⟨v,mem⟩:c)).comap (permute c)
  have inside : fixed≤L := by
    intro g hg
    have h : translateChoice g.val v=v := congrArg (fun s:c=>s.val) hg
    apply (fixed_iff g.val v).mpr
    simpa only [translateChoice_mul,inv_mul_cancel,translateChoice_one] using (congrArg (translateChoice g.val⁻¹) h).symm
  let _ : L.FiniteIndex := Subgroup.finiteIndex_of_le inside
  exact finite_index_intersection (orientationStabilizer v) (stabilizer c) free

theorem quotients (c:Finset (Orientation seeds)) (cube:IsDualCube c)
    (vf:∀v∈c,FreeSub (orientationStabilizer v)) (requests:List (Subgroup (stabilizer c)×stabilizer c))
    (fg:∀r∈requests,r.1.FG) (bad:∀r∈requests,r.2∉r.1) :
    ∃N:FiniteIndexNormalSubgroup (stabilizer c),∀r∈requests,
      QuotientGroup.mk' N.toSubgroup r.2∉r.1.map (QuotientGroup.mk' N.toSubgroup) := by
  obtain ⟨v,member,_,_,_,_⟩ := cube
  obtain ⟨F,finiteIndex,free⟩ := (WellNestedWordProblem.FreeIndex.isVirtuallyFree_iff_exists_finiteIndex_and_isFreeGroup _).mp (stabilizer_free c v member (vf v member))
  exact WellNestedWordProblem.CubicalGeometry.Schreier.finite_quotient F requests fg bad

theorem preserves_iff {c:Finset (Orientation seeds)} {g:G} :
    g∈stabilizer c ↔ c.image (translateChoice g)=c := by
  classical
  constructor
  · intro yes
    apply Finset.Subset.antisymm
    · rintro x mem; obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp mem; exact (yes _).mpr hv
    · intro x hx; refine Finset.mem_image.mpr ⟨translateChoice g⁻¹ x,((stabilizer c).inv_mem yes _).mpr hx,?_⟩
      simp [translateChoice_mul]
  · intro eq v
    constructor
    · intro h; rw [←eq] at h
      obtain ⟨u,hu,same⟩ := Finset.mem_image.mp h
      have : u=v := by simpa only [translateChoice_mul,inv_mul_cancel,translateChoice_one] using congrArg (translateChoice g⁻¹) same
      exact this ▸ hu
    · intro h; rw [←eq]; exact Finset.mem_image_of_mem _ h

#print axioms quotients
end WellNestedWordProblem.Geometry.Walls.CubicalCenter
