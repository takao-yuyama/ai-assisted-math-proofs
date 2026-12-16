import WellNestedWordProblem.MalnormalSpecialQuotients.FiniteMetricOrbitBanks
import WellNestedWordProblem.MalnormalSpecialQuotients.SubsetSeparation

/-! In a sufficiently deep saturation of a subgroup, all short
transports of its cocompact core belong to the actual subgroup.
The action is allowed to have finite point stabilizers. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients

open WellNestedWordProblem.Geometry
noncomputable section

variable {G V : Type} [Group G] [MulAction G V]

theorem saturated_subgroup_eliminates_short_moves
    (D : Distance V) (iso : ∀ (g : G) x y,D.d (g • x) (g • y)=D.d x y)
    (proper : ∀ x R,{g : G | D.d x (g • x)≤R}.Finite)
    (H : Subgroup G) (B : Set V) (bank : HasOrbitBank H B) (sep : SubsetSeparable (H : Set G))
    (R : ℕ) (given : FiniteIndexNormalSubgroup G) :
    ∃ N : FiniteIndexNormalSubgroup G,N.toSubgroup≤given.toSubgroup ∧
      ∀ g∈saturation H N,∀ x∈B,∀ y∈B,D.d x (g • y)≤R → g∈H := by
  obtain ⟨I,finite,u,read⟩ := bank
  let _ : Finite I := finite
  let bad (i j : I) := {g : G | D.d (u i) (g • u j)≤R ∧ g∉H}
  have small (i j : I) : (bad i j).Finite := by
    apply (proper (u j) (D.d (u j) (u i)+R)).subset
    intro g hg
    exact (D.triangle (u j) (u i) (g • u j)).trans (Nat.add_le_add_left hg.1 _)
  let _ (i j : I) : Finite (bad i j) := (small i j).to_subtype
  let F := Σ i : I,Σ j : I,bad i j
  let q (f : F) : G := f.2.2.val
  obtain ⟨N,below,avoid⟩ := separate_finite_family given (fun _ : F=>(H : Set G)) q
    (fun f=>sep _ f.2.2.property.2)
  refine ⟨N,below,?_⟩
  intro g member x atX y atY near
  obtain ⟨i,h,rfl⟩ := read.symm ▸ atX
  obtain ⟨j,k,rfl⟩ := read.symm ▸ atY
  let t := h.val⁻¹*g*k.val
  have hit : t∈saturation H N :=
    (saturation H N).mul_mem ((saturation H N).mul_mem
      (subgroup_le_saturation H N (H.inv_mem h.property)) member)
      (subgroup_le_saturation H N k.property)
  have dist : D.d (u i) (t • u j)≤R := by
    have eq := iso h.val⁻¹ (h.val • u i) (g • (k.val • u j))
    rw [inv_smul_smul,←mul_smul,←mul_smul] at eq
    exact eq.trans_le near
  have inside : t∈H := by
    by_contra miss
    let f : F := ⟨i,j,⟨t,dist,miss⟩⟩
    obtain ⟨z,hz,eq⟩ := saturation_same_class hit
    exact (avoid f).avoid_matching_product hz eq
  have same : h.val*t*k.val⁻¹=g := by
    dsimp [t]
    group
  exact same ▸ H.mul_mem (H.mul_mem h.property inside) (H.inv_mem k.property)

end
end WellNestedWordProblem.MalnormalSpecialQuotients

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.saturated_subgroup_eliminates_short_moves
