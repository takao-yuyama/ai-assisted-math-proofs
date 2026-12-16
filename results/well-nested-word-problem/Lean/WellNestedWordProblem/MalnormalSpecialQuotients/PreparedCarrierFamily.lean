import WellNestedWordProblem.MalnormalSpecialQuotients.FiniteFamilyOrbitBanks
import WellNestedWordProblem.MalnormalSpecialQuotients.SimultaneousBasedCovers

/-! One based refinement prepares a specified finite family of
carriers for all later refinements. Both the short-move and
thickened contact conclusions are hereditary under inclusion. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients

open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.MalnormalSpecialQuotients.Superconvex
open scoped Pointwise
noncomputable section

variable {G W I : Type} [Group G] [MulAction G W] {D : Distance W}

theorem prepare_finite_based_carrier_family [Finite I]
    (isometric : ∀ (g : G) (x y : W), D.d (g • x) (g • y)=D.d x y)
    (proper : ∀ (x : W) (R : ℕ), {y | D.d y x≤R}.Finite)
    (free : ∀ (x : W) (g h : G), g • x=h • x → g=h)
    (A : I→Set W) (P : I→Subgroup G) (bank : ∀ i, HasOrbitBank (P i) (A i))
    (b : W) (base : ∀ i, b∈A i)
    (sep : ∀ i j, SubsetSeparable ((P i : Set G)*(P j : Set G)))
    (R S : ℕ) (retained given : Subgroup G) [given.FiniteIndex]
    (inside : retained≤given) (keep : ∀ i, retained≤P i) :
    ∃ N : Subgroup G, N.FiniteIndex ∧ retained≤N ∧ N≤given ∧
      (∀ i (g : G), g∈N → ∀ x∈A i, ∀ y∈A i, D.d x (g • y)≤R → g∈P i) ∧
      (∀ i j (g : G), g∈N → (Superconvex.neighborhood D (A i) S∩g • A j).Nonempty →
        (A i∩g • A j).Nonempty) := by
  classical
  choose J finite u read using bank
  let _ : ∀ i, Finite (J i) := finite
  choose F finiteF v far using fun i => finite_orbit_bank_for_thickening isometric proper (P i) (u i) S
  let _ : ∀ i, Finite (F i) := finiteF
  obtain ⟨N₀,idx,protect,below,safe⟩ := simultaneous_based_neighborhoods J isometric proper free P u
    (fun _ => R) (fun i => sep i i) retained given inside keep
  let _ : N₀.FiniteIndex := idx
  obtain ⟨N,finiteN,keeps,refines,factor⟩ := simultaneous_based_transport_factorizations
    (fun i : I×I => F i.1) (fun i => J i.2) free (fun i => P i.1) (fun i => P i.2)
    (fun i => v i.1) (fun i => u i.2) (fun i => sep i.1 i.2) retained N₀ protect (fun i => keep i.1)
  refine ⟨N,finiteN,keeps,refines.trans below,?_,?_⟩
  · intro i g hg
    simpa only [read i] using safe i g (refines hg)
  · intro i j g hg hit
    have left : orbitBank (P i) (v i)=Superconvex.neighborhood D (A i) S := by rw [far i,read i]
    have tested := factor (i,j) g hg (by rwa [left,read j])
    obtain ⟨p,hp,q,hq,eq⟩ := Set.mem_mul.mp tested
    have pin : p • b∈A i := by
      rw [←read i]
      exact orbit_bank_stable (P i) (u i) ⟨p,hp⟩ ((read i).symm ▸ base i)
    have qin : q⁻¹ • b∈A j := by
      rw [←read j]
      exact orbit_bank_stable (P j) (u j) ⟨q⁻¹,(P j).inv_mem hq⟩ ((read j).symm ▸ base j)
    refine ⟨p • b,pin,q⁻¹ • b,qin,?_⟩
    change g • (q⁻¹ • b)=p • b
    rw [←eq,mul_smul,smul_inv_smul]

end
end WellNestedWordProblem.MalnormalSpecialQuotients

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.prepare_finite_based_carrier_family
