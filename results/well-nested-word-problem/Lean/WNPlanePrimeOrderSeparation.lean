import WNPlaneHyperbolicFiniteIndex

namespace WNPlane.HyperbolicTorsion
open WellNestedWordProblem.Geometry
open MullerSchupp.CenterGeometry (Marking)
attribute [local instance] WNPlane.projectInstance
variable {G T : Type} [Group G] {ev : T → G}

/-- It suffices to detect prime-order elements in the ordinary torsion ball.
A power of any nonidentity torsion element has prime order, and its entire
cyclic group can be conjugated into that same ball. -/
theorem torsion_separation_of_bounded_prime_order (m : Marking ev) {C : ℕ}
    (hyp : Rips.FourPoint (wordDistance m) C)
    (detect : ∀ y ∈ ball m (2*C+1), (orderOf y).Prime →
      ∃ L : FiniteIndexNormalSubgroup G, y ∉ L)
    (x : G) (ne : x ≠ 1) (tor : IsOfFinOrder x) :
    ∃ L : FiniteIndexNormalSubgroup G, x ∉ L := by
  obtain ⟨p, prime, dvd⟩ := Nat.exists_prime_and_dvd (fun h => ne (orderOf_eq_one_iff.mp h))
  let a := x ^ (orderOf x / p)
  have ord : orderOf a = p := orderOf_pow_orderOf_div (orderOf_pos_iff.mpr tor).ne' dvd
  let _ : Finite (Subgroup.zpowers x) := tor.finite_zpowers
  obtain ⟨g, small⟩ := conjugate_into_ball m hyp (Subgroup.zpowers x)
  have inside := small a ((Subgroup.zpowers x).pow_mem (Subgroup.mem_zpowers x) _)
  let e := MulAut.conj g⁻¹
  have ball_mem : e a ∈ ball m (2*C+1) := by simpa [e, MulAut.conj_apply] using inside
  have ep : (orderOf (e a)).Prime := (show orderOf (e a) = p from (orderOf_injective e.toMonoidHom e.injective a).trans ord) ▸ prime
  obtain ⟨L, outside⟩ := detect (e a) ball_mem ep
  refine ⟨L, fun hx => outside ?_⟩
  change e a ∈ L.toSubgroup
  simpa [e, MulAut.conj_apply] using L.isNormal'.conj_mem a (L.toSubgroup.pow_mem hx _) g⁻¹

/-- Invisible nonidentity torsion yields an invisible prime-order element
in the ordinary torsion ball. -/
theorem bounded_invisible_prime_order (m : Marking ev) {C : ℕ}
    (hyp : Rips.FourPoint (wordDistance m) C) {x : G} (ne : x ≠ 1) (tor : IsOfFinOrder x)
    (invisible : ∀ L : FiniteIndexNormalSubgroup G, x ∈ L) :
    ∃ y ∈ ball m (2*C+1), (orderOf y).Prime ∧ ∀ L : FiniteIndexNormalSubgroup G, y ∈ L := by
  classical
  by_contra missing
  have detect (y : G) (hy : y ∈ ball m (2*C+1)) (prime : (orderOf y).Prime) :
      ∃ L : FiniteIndexNormalSubgroup G, y ∉ L := by
    by_contra dead
    apply missing ⟨y, hy, prime, ?_⟩
    intro L
    by_contra outside
    exact dead ⟨L, outside⟩
  obtain ⟨L, outside⟩ := torsion_separation_of_bounded_prime_order m hyp detect x ne tor
  exact outside (invisible L)

/-- Bounded prime-order separation is equivalent to the existence of
a torsion-free normal subgroup of finite index. -/
theorem torsionfree_index_iff_prime_separation (m : Marking ev) {C : ℕ}
    (hyp : Rips.FourPoint (wordDistance m) C) :
    (∃ N : Subgroup G, N.Normal ∧ N.FiniteIndex ∧ ∀ x ∈ N, IsOfFinOrder x → x = 1) ↔
      (∀ y ∈ ball m (2*C+1), (orderOf y).Prime → ∃ L : FiniteIndexNormalSubgroup G, y ∉ L) := by
  constructor
  · rintro ⟨N, normal, finite, pure⟩ y _ prime
    let L : FiniteIndexNormalSubgroup G :=
      { toSubgroup := N, isNormal' := normal, isFiniteIndex' := finite }
    refine ⟨L, fun member => ?_⟩
    have unit := pure y member (orderOf_pos_iff.mp prime.pos)
    exact Nat.not_prime_one (by simpa [unit] using prime)
  · intro detect
    exact torsionfree_index m hyp (fun x _ ne tor =>
      torsion_separation_of_bounded_prime_order m hyp detect x ne tor)

#print axioms torsionfree_index_iff_prime_separation
#print axioms torsion_separation_of_bounded_prime_order
#print axioms bounded_invisible_prime_order
end WNPlane.HyperbolicTorsion
