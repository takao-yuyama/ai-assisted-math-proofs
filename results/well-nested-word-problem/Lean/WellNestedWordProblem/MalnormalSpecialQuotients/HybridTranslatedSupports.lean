import WellNestedWordProblem.MalnormalSpecialQuotients.FiniteFamilyOrbitBanks
import WellNestedWordProblem.MalnormalSpecialQuotients.HybridBoundarySeparation
import Mathlib.GroupTheory.Coset.Basic

/-! The translates of a thickened wall support with a cocompact
stabilizer are locally finite when indexed by stabilizer cosets.
Hence finitely many common wall orbits can disagree on the two
collar copies at a fixed site only in finitely many instances. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical
open scoped Pointwise
noncomputable section

variable {G X : Type} [Group G] [MulAction G X]

private theorem orbit_bank_set_invariant {H : Subgroup G} {T : Set X}
    (bank : HasOrbitBank H T) (h : G) (inside : h∈H) : h • T=T := by
  obtain ⟨I,_,u,read⟩ := bank
  rw [←read]
  apply Set.Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact orbit_bank_stable H u ⟨h,inside⟩ hx
  · intro x hx
    exact ⟨h⁻¹ • x,orbit_bank_stable H u ⟨h⁻¹,H.inv_mem inside⟩ hx,smul_inv_smul h x⟩

def translatedWallSupport (H : Subgroup G) (T : Set X) (bank : HasOrbitBank H T) : G⧸H→Set X :=
  Quotient.lift (fun g=>g • T) (by
    intro g h rel
    have keep := orbit_bank_set_invariant bank (g⁻¹*h) (QuotientGroup.leftRel_apply.mp rel)
    have eq := congrArg (g • ·) keep
    simpa only [smul_smul,mul_inv_cancel_left] using eq.symm)

@[simp] theorem translated_wall_support_at_point (H : Subgroup G) (T : Set X) (bank : HasOrbitBank H T) (g : G) :
    translatedWallSupport H T bank (QuotientGroup.mk g)=g • T := rfl

private theorem finite_moves_between_points
    (finite : ∀ x : X,Finite (MulAction.stabilizer G x)) (x y : X) :
    {g : G | g • x=y}.Finite := by
  by_cases exists_ : ∃ g : G,g • x=y
  · obtain ⟨g,hit⟩ := exists_
    let _ : Finite (MulAction.stabilizer G x) := finite x
    apply (Set.finite_range (fun h : MulAction.stabilizer G x=>g*h.val)).subset
    intro z hz
    have fixes : (g⁻¹*z) • x=x := by
      rw [mul_smul,show z • x=y from hz,←hit,inv_smul_smul]
    exact ⟨⟨g⁻¹*z,fixes⟩,mul_inv_cancel_left g z⟩
  · exact Set.finite_empty.subset (fun z hz=>(exists_ ⟨z,hz⟩).elim)

theorem translated_wall_supports_locally_finite
    (finite : ∀ x : X,Finite (MulAction.stabilizer G x))
    (H : Subgroup G) (T : Set X) (bank : HasOrbitBank H T) (x : X) :
    {q : G⧸H | x∈translatedWallSupport H T bank q}.Finite := by
  obtain ⟨I,idx,u,read⟩ := bank
  let U (i : I) := {g : G | g • u i=x}
  let Q := ⋃ i,(QuotientGroup.mk : G→G⧸H) '' U i
  have whole : Q.Finite := Set.finite_iUnion (fun i=>(finite_moves_between_points finite (u i) x).image _)
  apply whole.subset
  intro q member
  obtain ⟨g,rfl⟩ := Quotient.mk_surjective q
  change x∈g • T at member
  obtain ⟨z,hz,rfl⟩ := member
  obtain ⟨i,h,rfl⟩ := read.symm ▸ hz
  apply Set.mem_iUnion.mpr
  refine ⟨i,g*h.val,by change (g*h.val) • u i=g • (h.val • u i);rw [mul_smul],?_⟩
  apply QuotientGroup.eq.mpr
  simpa only [mul_inv_rev,mul_assoc,inv_mul_cancel,mul_one] using H.inv_mem h.property

theorem finite_translated_supports_for_finite_wall_orbits
    {I : Type} [Finite I] (finite : ∀ x : X,Finite (MulAction.stabilizer G x))
    (H : I→Subgroup G) (T : I→Set X) (banks : ∀ i,HasOrbitBank (H i) (T i)) (x : X) :
    {q : (i : I)×(G⧸H i) | x∈translatedWallSupport (H q.1) (T q.1) (banks q.1) q.2}.Finite := by
  let region (i : I) := {q : G⧸H i | x∈translatedWallSupport (H i) (T i) (banks i) q}
  have per (i : I) : (region i).Finite := translated_wall_supports_locally_finite finite _ _ _ x
  exact (Set.finite_iUnion (fun i=>(per i).image (Sigma.mk i))).subset (by
    rintro ⟨i,q⟩ inside
    exact Set.mem_iUnion.mpr ⟨i,q,inside,rfl⟩)

end
end WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls.finite_translated_supports_for_finite_wall_orbits
