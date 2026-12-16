import WellNestedWordProblem.MalnormalSpecialQuotients.OrbitIntersection

/-! For an isometric action, passing to a finite-index subgroup
changes the coarse distance to a based orbit by a bounded amount. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.Superconvex

open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore
noncomputable section

variable {G V : Type} [Group G] [MulAction G V] {D : Distance V}

/-- Every point of the original orbit is uniformly close to the
orbit of a finite-index subgroup. -/
theorem finite_index_orbit_near (o : V)
    (iso : ∀ g : G, ∀ x y : V,D.d (g • x) (g • y) = D.d x y)
    (H : Subgroup G) [H.FiniteIndex] :
    ∃ B : ℕ, ∀ g : G, ∃ h : H, D.d (g • o) (h.val • o) ≤ B := by
  classical
  let _ : Fintype (G ⧸ H) := Fintype.ofFinite _
  let cost (q : G ⧸ H) := D.d (q.out⁻¹ • o) o
  refine ⟨Finset.univ.sup cost,?_⟩
  intro g
  let q : G ⧸ H := QuotientGroup.mk g⁻¹
  have eq : (QuotientGroup.mk q.out : G ⧸ H) = QuotientGroup.mk g⁻¹ := QuotientGroup.out_eq' q
  have in_H : g*q.out ∈ H := by
    simpa only [mul_inv_rev,inv_inv] using H.inv_mem (QuotientGroup.eq.mp eq)
  let h : H := ⟨g*q.out,in_H⟩
  have move : h.val • (q.out⁻¹ • o) = g • o := by
    rw [←mul_smul]
    change ((g*q.out)*q.out⁻¹) • o = g • o
    rw [mul_inv_cancel_right]
  refine ⟨h,?_⟩
  calc
    D.d (g • o) (h.val • o) = D.d (h.val • (q.out⁻¹ • o)) (h.val • o) :=
      congrArg (fun x => D.d x (h.val • o)) move.symm
    _ = cost q := iso _ _ _
    _ ≤ Finset.univ.sup cost := Finset.le_sup (Finset.mem_univ q)

/-- Restriction to an action through a homomorphism with finite-index
range preserves cocompactness of a subgroup on a specified set. -/
theorem cocompact_comap {A : Type} [Group A] (φ : A →* G) [φ.range.FiniteIndex]
    (o : V) (iso : ∀ g : G, ∀ x y : V,D.d (g • x) (g • y) = D.d x y)
    (H : Subgroup G) (Y : Set V) (r : ℕ) (near : Y ⊆ orbitNear (D := D) o H r) :
    letI := MulAction.compHom V φ
    ∃ R : ℕ, Y ⊆ orbitNear (D := D) o (H.comap φ) R := by
  let K := φ.range.subgroupOf H
  obtain ⟨B,short⟩ := finite_index_orbit_near (G := H) o (fun g x y => iso g.val x y) K
  refine ⟨r+B,?_⟩
  intro x hx
  obtain ⟨h,dh⟩ := near hx
  obtain ⟨k,dk⟩ := short h
  obtain ⟨a,read⟩ := k.property
  have ha : a ∈ H.comap φ := by
    change φ a ∈ H
    rw [read]
    exact k.val.property
  have dd : D.d (h.val • o) (φ a • o) ≤ B := by rw [read]; exact dk
  exact ⟨⟨a,ha⟩,(D.triangle x (h.val • o) (φ a • o)).trans (Nat.add_le_add dh dd)⟩

end
end WellNestedWordProblem.MalnormalSpecialQuotients.Superconvex

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.Superconvex.finite_index_orbit_near
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.Superconvex.cocompact_comap
