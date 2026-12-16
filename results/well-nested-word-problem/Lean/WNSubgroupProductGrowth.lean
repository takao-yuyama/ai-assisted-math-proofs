import WNLocalGrowth
import Mathlib.GroupTheory.SpecificGroups.VirtuallyCyclic

/-! Finitely generated pieces with polynomial intrinsic growth supply the
local hypothesis of the one-cut bound. No uniformity in those pieces is
assumed. -/
namespace WellNestedWordProblem.LocalGrowth
open PolynomialGrowth WNPlane
open scoped Pointwise
variable {G : Type} [Group G] [DecidableEq G]

theorem locally_polynomial_of_fg (H : Subgroup G)
    (hyp : ∀ J : Subgroup G, J≤H → J.FG → HasPolynomialGrowth J) :
    LocallyPolynomial H := by
  classical
  intro Y inH
  let J := Subgroup.closure (Y:Set G)
  have hJ : J.FG := ⟨Y,rfl⟩
  have below : J≤H := (Subgroup.closure_le _).mpr inH
  let lift (y : Y) : J := ⟨y.val,Subgroup.subset_closure y.property⟩
  let B := Finset.univ.image lift
  have mapped : B.image J.subtype=Y := by
    ext g
    constructor
    · intro hg
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hg
      obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hz
      exact y.property
    · intro hg
      exact Finset.mem_image.mpr ⟨lift ⟨g,hg⟩,Finset.mem_image.mpr ⟨⟨g,hg⟩,Finset.mem_univ _,rfl⟩,rfl⟩
  obtain ⟨e,pbounds⟩ := OMA.exists_growth_degree (hyp J below hJ)
  obtain ⟨a,ha,bounds⟩ := pbounds (B:Set J) B.finite_toSet
  refine ⟨a,e,ha.le,?_⟩
  intro n positive
  have project : (B^n).image J.subtype=Y^n := (Finset.image_pow J.subtype B n).trans (congrArg (·^n) mapped)
  have card : (Y^n).card=(B^n).card := by rw [←project,Finset.card_image_of_injective _ J.subtype_injective]
  have balls : (↑(B^n):Set J)⊆cayleyBall (B:Set J) n := by
    simpa only [Nat.one_mul] using powers_in_ball (d:=1) (show (B:Set J)⊆cayleyBall (B:Set J) 1 from
      fun z hz => mem_cayleyBall_one_of_mem hz) n
  have h := Set.ncard_le_ncard balls (finite_cayleyBall B.finite_toSet n)
  rw [Set.ncard_coe_finset] at h
  rw [card]
  exact (show ((B^n).card:ℝ) ≤ growthFunction (B:Set J) n by exact_mod_cast h).trans (bounds n positive)

theorem locally_polynomial_of_locally_vc (H : Subgroup G)
    (loc : ∀ J : Subgroup G, J≤H → J.FG → Group.IsVirtuallyCyclic J) : LocallyPolynomial H :=
  locally_polynomial_of_fg H (fun J sub fg => by
    let _ : Group.FG J := (Group.fg_iff_subgroup_fg J).mpr fg
    let _ := loc J sub fg
    exact (PolynomialGrowth.hasPolynomialGrowth_iff_isVirtuallyNilpotent J).mpr (Group.IsVirtuallyCyclic.isVirtuallyNilpotent (G:=J)))

theorem locally_polynomial_of_locally_finite (H : Subgroup G)
    (loc : ∀ J : Subgroup G, J≤H → J.FG → Finite J) : LocallyPolynomial H :=
  locally_polynomial_of_fg H (fun J sub fg => by
    let _ := loc J sub fg
    exact OMA.finite_case.1)

#print axioms locally_polynomial_of_fg
end WellNestedWordProblem.LocalGrowth
