import WNGeometryBoundedCancellation

/-! Corner cancellation with arbitrary subgroup intersection.
One factor is chosen shortest modulo the common subgroup. -/
namespace WellNestedWordProblem.Geometry.Quasiconvex

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.TriangleCore
variable {G T : Type} [GroupLaw G] {ev : T → G}
attribute [local instance] Electric.Combing.toGroup

/-- For two quasiconvex subgroups, cancellation at the identity is
uniformly bounded when the identity is a closest point of the
intersection to the first endpoint. -/
theorem bounded_cancellation_of_nearest_intersection (m : Marking ev) (C : ℕ)
    (hyp : Rips.FourPoint (wordDistance m) C) (H J : Subgroup G) {r s : ℕ}
    (hH : IsQuasiconvex m H r) (hJ : IsQuasiconvex m J s) :
    ∃ K, ∀ h ∈ H, ∀ j ∈ J,
      (∀ k ∈ H ⊓ J, (wordDistance m).d 1 h ≤ (wordDistance m).d k h) →
        (wordDistance m).d 1 h+(wordDistance m).d 1 j ≤ (wordDistance m).d h j+K := by
  let D := wordDistance m
  obtain ⟨R,near⟩ := coarse_intersection m H J r (2*C+s)
  let t := R+1
  refine ⟨2*t,?_⟩
  intro h hh j hj nearest
  by_contra! bad
  obtain ⟨a,a0,a1,an⟩ := OrdinaryHyperbolicity.geodesic m 1 h
  obtain ⟨b,b0,b1,bn⟩ := OrdinaryHyperbolicity.geodesic m 1 j
  have ta := D.triangle 1 j h
  have tb := D.triangle 1 h j
  rw [D.symm j h] at ta
  change D.d h j+2*t < D.d 1 h+D.d 1 j at bad
  change a.n = D.d 1 h at an
  change b.n = D.d 1 j at bn
  have atA : t ≤ a.n := by omega
  have atB : t ≤ b.n := by omega
  have close := fellow hyp a b (a0.trans b0.symm) t atA atB
    (by rw [a1,b1]; change 2*t+D.d h j ≤ a.n+b.n; omega)
  obtain ⟨p,hp,dp⟩ := hH a (a0 ▸ H.one_mem) (a1 ▸ hh) t atA
  obtain ⟨q,hq,dq⟩ := hJ b (b0 ▸ J.one_mem) (b1 ▸ hj) t atB
  change D.d (a.v t) (b.v t) ≤ 2*C at close
  change D.d (b.v t) q ≤ s at dq
  have tri := D.triangle (a.v t) (b.v t) q
  obtain ⟨k,hk,dk⟩ := near (a.v t) p q hp hq dp
    (by change D.d (a.v t) q ≤ 2*C+s; omega)
  have kb := nearest k hk
  change D.d 1 h ≤ D.d k h at kb
  have tail : D.d (a.v t) h = a.n-t := by simpa only [a1] using a.to_last t atA
  have route := D.triangle k (a.v t) h
  rw [D.symm k (a.v t),tail] at route
  change D.d (a.v t) k ≤ R at dk
  dsimp [t] at *
  omega

/-- A right coset contains a shortest representative, whose inverse
is minimized towards the intersection as needed at the junction. -/
theorem nearest_right_coset (m : Marking ev) (H : Subgroup G) (x : G) :
    ∃ a ∈ H, ∀ b ∈ H, (wordDistance m).d 1 (x*a) ≤ (wordDistance m).d 1 (x*b) := by
  classical
  let D := wordDistance m
  let P (n : ℕ) := ∃ a ∈ H, D.d 1 (x*a) = n
  have inhabited : ∃ n, P n := ⟨_,1,H.one_mem,rfl⟩
  obtain ⟨a,ha,eq⟩ := Nat.find_spec inhabited
  exact ⟨a,ha,fun b hb => eq.symm ▸ Nat.find_min' inhabited (⟨b,hb,rfl⟩ : P (D.d 1 (x*b)))⟩

theorem nearest_inverse_of_right_coset (m : Marking ev) (H : Subgroup G) {u : G}
    (best : ∀ k ∈ H, (wordDistance m).d 1 u ≤ (wordDistance m).d 1 (u*k)) :
    ∀ k ∈ H, (wordDistance m).d 1 u⁻¹ ≤ (wordDistance m).d k u⁻¹ := by
  let D := wordDistance m
  intro k hk
  have hu := MullerSchupp.CenterGeometry.dist_translate m.norm u 1 u⁻¹
  have hk' := MullerSchupp.CenterGeometry.dist_translate m.norm u k u⁻¹
  change D.d (u*1) (u*u⁻¹) = D.d 1 u⁻¹ at hu
  change D.d (u*k) (u*u⁻¹) = D.d k u⁻¹ at hk'
  rw [mul_one,mul_inv_cancel,D.symm u 1] at hu
  rw [mul_inv_cancel,D.symm (u*k) 1] at hk'
  rw [←hu,←hk']
  exact best k hk

end WellNestedWordProblem.Geometry.Quasiconvex

#print axioms WellNestedWordProblem.Geometry.Quasiconvex.bounded_cancellation_of_nearest_intersection
#print axioms WellNestedWordProblem.Geometry.Quasiconvex.nearest_inverse_of_right_coset
