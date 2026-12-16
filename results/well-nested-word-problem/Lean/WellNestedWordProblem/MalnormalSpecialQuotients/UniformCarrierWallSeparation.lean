import WellNestedWordProblem.CubicalGeometry.TreeWallsFiniteStabilizers
import WellNestedWordProblem.MalnormalSpecialQuotients.FiniteFamilyOrbitBanks

/-! Cocompactness on a carrier promotes proper wall separation
from one orbit to uniform separation throughout the carrier. -/
namespace WellNestedWordProblem.Geometry.Walls

open WellNestedWordProblem.MalnormalSpecialQuotients WellNestedWordProblem.Geometry
open MullerSchupp.GroupComparisons (GroupLaw)
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {G X W : Type}

section Group
variable [Group G] [MulAction G X] [MulAction G W]
variable {D : Distance X} (side : W→X→Bool)

theorem uniform_separation_in_carrier_of_group_orbit
    (natural : ∀ (g : G) w x,side (g • w) (g • x)=side w x)
    (finite : ∀ x y,(physicalSeparators side x y).Finite)
    (isometric : ∀ (g : G) x y,D.d (g • x) (g • y)=D.d x y)
    {A : Set X} (bank : HasOrbitBank (⊤ : Subgroup G) A) (o : X)
    (proper : ∀ B,{g : G | (physicalSeparators side o (g • o)).ncard≤B}.Finite) :
    ∀ B,∃ R : ℕ,∀ x∈A,∀ y∈A,R<D.d x y → B<(physicalSeparators side x y).ncard := by
  classical
  obtain ⟨I,finiteI,u,reps⟩ := bank
  let _ : Finite I := finiteI
  let _ : Fintype I := Fintype.ofFinite I
  let A₀ := Finset.univ.sup (fun i : I=>D.d o (u i))
  let A₁ := Finset.univ.sup (fun i : I=>(physicalSeparators side o (u i)).ncard)
  let A₂ := Finset.univ.sup (fun i : I=>(physicalSeparators side (u i) o).ncard)
  intro B
  let pool := (proper (A₁+B+A₂)).toFinset
  let R := pool.sup (fun g : G=>D.d o (g • o))
  refine ⟨A₀+R+A₀,?_⟩
  intro x hx y hy far
  by_contra! small
  obtain ⟨i,g,rfl⟩ := reps.symm ▸ hx
  obtain ⟨j,h,rfl⟩ := reps.symm ▸ hy
  have read₁ : (physicalSeparators side (g.val • o) (g.val • u i)).ncard≤A₁ := by
    rw [physical_wall_count_smul side natural]
    exact Finset.le_sup (f:=fun i : I=>(physicalSeparators side o (u i)).ncard) (Finset.mem_univ _)
  have read₂ : (physicalSeparators side (h.val • u j) (h.val • o)).ncard≤A₂ := by
    rw [physical_wall_count_smul side natural]
    exact Finset.le_sup (f:=fun i : I=>(physicalSeparators side (u i) o).ncard) (Finset.mem_univ _)
  have total : (physicalSeparators side (g.val • o) (h.val • o)).ncard≤A₁+B+A₂ := by
    have line := physical_wall_triangle side finite (g.val • o) (h.val • u j) (h.val • o)
    have first := physical_wall_triangle side finite (g.val • o) (g.val • u i) (h.val • u j)
    omega
  have rel := physical_wall_count_smul side natural g.val⁻¹ (g.val • o) (h.val • o)
  rw [inv_smul_smul,←mul_smul] at rel
  have inPool : g.val⁻¹*h.val∈pool := (proper _).mem_toFinset.mpr (rel.trans_le total)
  have close : D.d (g.val • o) (h.val • o)≤R := by
    have translate := isometric g.val⁻¹ (g.val • o) (h.val • o)
    rw [inv_smul_smul,←mul_smul] at translate
    exact translate ▸ Finset.le_sup (f:=fun g : G=>D.d o (g • o)) inPool
  have ends (i : I) (g : G) : D.d (g • o) (g • u i)≤A₀ := by
    rw [isometric]
    exact Finset.le_sup (f:=fun i : I=>D.d o (u i)) (Finset.mem_univ _)
  have fromX := ends i g.val
  have toY := ends j h.val
  rw [D.symm (g.val • o) (g.val • u i)] at fromX
  have one := D.triangle (g.val • u i) (g.val • o) (h.val • o)
  have two := D.triangle (g.val • u i) (h.val • o) (h.val • u j)
  omega

end Group

variable [GroupLaw G] [MulAction G X] [MulAction G W]
variable {D : Distance X} (side : W→X→Bool)

theorem uniform_separation_in_carrier_of_proper_orbit
    (natural : ∀ (g : G) w x,side (g • w) (g • x)=side w x)
    (finite : ∀ x y,(physicalSeparators side x y).Finite)
    (isometric : ∀ (g : G) x y,D.d (g • x) (g • y)=D.d x y)
    {A : Set X} (bank : HasOrbitBank (⊤ : Subgroup G) A) (o : X)
    (proper : ∀ B,{g : G | (physicalSeparators side o (g • o)).ncard≤B}.Finite) :
    ∀ B,∃ R : ℕ,∀ x∈A,∀ y∈A,R<D.d x y → B<(physicalSeparators side x y).ncard :=
  uniform_separation_in_carrier_of_group_orbit side natural finite isometric bank o proper

end
end WellNestedWordProblem.Geometry.Walls

#print axioms WellNestedWordProblem.Geometry.Walls.uniform_separation_in_carrier_of_proper_orbit
