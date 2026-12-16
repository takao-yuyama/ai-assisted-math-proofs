import WellNestedWordProblem.MalnormalSpecialQuotients.BasedOrbitEmbedding
import WellNestedWordProblem.MalnormalSpecialQuotients.SuperconvexNeighborhood

/-! Finite orbit banks persist under bounded metric thickening.
The cover tests retain the original carrier group, so a short move
between two distinct carrier elevations is impossible. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients

open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.MalnormalSpecialQuotients.Superconvex
open scoped Pointwise
noncomputable section

variable {G W I : Type} [Group G] [MulAction G W] {D : Distance W}

theorem finite_orbit_bank_for_thickening [Finite I]
    (isometric : ∀ (g : G) (x y : W), D.d (g • x) (g • y)=D.d x y)
    (proper : ∀ (w : W) (R : ℕ), {x | D.d x w≤R}.Finite)
    (P : Subgroup G) (u : I→W) (R : ℕ) :
    ∃ (J : Type) (_ : Finite J) (v : J→W),
      orbitBank P v=Superconvex.neighborhood D (orbitBank P u) R := by
  let U := ⋃ i : I, {x | D.d x (u i)≤R}
  have finite : U.Finite := Set.finite_iUnion (fun i => proper (u i) R)
  refine ⟨U,finite.to_subtype,Subtype.val,?_⟩
  ext x
  constructor
  · rintro ⟨v,g,rfl⟩
    obtain ⟨i,near⟩ := Set.mem_iUnion.mp v.property
    refine ⟨g.val • u i,⟨i,g,rfl⟩,?_⟩
    rw [isometric]
    exact near
  · rintro ⟨y,⟨i,g,rfl⟩,near⟩
    let v : W := g.val⁻¹ • x
    have position : g.val • v=x := smul_inv_smul ..
    have close : D.d v (u i)≤R := by
      rw [←isometric g.val v (u i),position]
      exact near
    exact ⟨⟨v,Set.mem_iUnion.mpr ⟨i,close⟩⟩,g,position⟩

/-- A normal cover prevents two distinct translates of the same
carrier from meeting each other's prescribed neighbourhood. -/
theorem finite_cover_for_no_short_carrier_moves [Finite I]
    (isometric : ∀ (g : G) (x y : W), D.d (g • x) (g • y)=D.d x y)
    (proper : ∀ (w : W) (R : ℕ), {x | D.d x w≤R}.Finite)
    (free : ∀ (w : W) (g h : G), g • w=h • w → g=h)
    (P : Subgroup G) (u : I→W) (R : ℕ)
    (sep : SubsetSeparable ((P : Set G)*(P : Set G)))
    (given : FiniteIndexNormalSubgroup G) :
    ∃ N : FiniteIndexNormalSubgroup G, N.toSubgroup≤given.toSubgroup ∧
      ∀ k∈N.toSubgroup, ∀ x∈orbitBank P u, ∀ y∈orbitBank P u, D.d x (k • y)≤R → k∈P := by
  obtain ⟨J,finite,v,read⟩ := finite_orbit_bank_for_thickening isometric proper P u R
  let _ : Finite J := finite
  obtain ⟨N,below,test⟩ := finite_cover_for_embedded_orbit_bank free P v sep given
  refine ⟨N,below,?_⟩
  intro k hk x hx y hy close
  have cy : y∈orbitBank P v := by
    rw [read]
    exact ⟨y,hy,(D.refl _).le.trans (Nat.zero_le _)⟩
  have cx : k • y∈orbitBank P v := by
    rw [read]
    exact ⟨x,hx,(D.symm _ _).le.trans close⟩
  exact test k (quotient_kernel_le_saturation P N hk) (k • y) cx y cy rfl

end
end WellNestedWordProblem.MalnormalSpecialQuotients

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.finite_cover_for_no_short_carrier_moves
