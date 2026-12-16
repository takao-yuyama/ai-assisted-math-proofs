import WellNestedWordProblem.MalnormalSpecialQuotients.GateBridgeBounds

/-! A shortest concatenation can change pieces only with bounded
cancellation if the gate into the second piece stays in the first.
This is the gated, discrete form of the collar projection estimate. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts

open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge
variable {V : Type} {D : Distance V}

theorem minimal_gated_join_limits_fellow_travel
    {H C : Set V} (convex : Convex D H) (gated : Gated D C)
    {a b c p q : V} (bh : b∈H) (bc : b∈C) (hp : p∈H) (hq : q∈C)
    (left : D.d a p+D.d p b=D.d a b) (right : D.d b q+D.d q c=D.d b c)
    (shortest : ∀ z∈H∩C,D.d a b+D.d b c≤D.d a z+D.d z c) :
    D.d p b+D.d b q≤D.d p q := by
  obtain ⟨z,gate⟩ := gated p
  have zh := gate_preserves_convex_side convex gate bc hp bh
  have comparison := shortest z ⟨zh,gate.1⟩
  have route := gate.2 q hq
  have aBound := D.triangle a p z
  have cBound := D.triangle z q c
  omega

theorem minimal_gated_join_has_bounded_cancellation
    (δ : ℕ) (hyp : Rips.FourPoint D δ) (geo : Geodesic D)
    {H C : Set V} (cvH : Convex D H) (cvC : Convex D C) (gated : Gated D C)
    {a b c : V} (ha : a∈H) (hb : b∈H) (bc : b∈C) (cc : c∈C)
    (shortest : ∀ z∈H∩C,D.d a b+D.d b c≤D.d a z+D.d z c) :
    D.d a b+D.d b c≤D.d a c+(2*δ+1) := by
  by_contra! large
  obtain ⟨α,first,last,length⟩ := geo b a
  obtain ⟨β,first',last',length'⟩ := geo b c
  let t := δ+1
  rw [D.symm a b,←length,←length'] at large
  have triangle₁ := D.triangle a c b
  rw [D.symm c b,D.symm a b,←length,←length'] at triangle₁
  have triangle₂ := D.triangle b a c
  rw [←length,←length'] at triangle₂
  have lt : t≤α.n := by dsimp [t];omega
  have rt : t≤β.n := by dsimp [t];omega
  have near := fellow hyp α β (first.trans first'.symm) t lt rt
    (by rw [last,last']; dsimp [t];omega)
  have pFirst : D.d (α.v t) b=t := by rw [←first,D.symm,α.from_first t lt]
  have qFirst : D.d b (β.v t)=t := by rw [←first',β.from_first t rt]
  have pLast : D.d a (α.v t)=α.n-t := by rw [←last,D.symm,α.to_last t lt]
  have qLast : D.d (β.v t) c=β.n-t := by rw [←last',β.to_last t rt]
  have hp := cvH b hb a ha (α.v t) (by
    rw [D.symm b (α.v t),D.symm (α.v t) a,pFirst,pLast,←length];omega)
  have hq := cvC b bc c cc (β.v t) (by rw [qFirst,qLast,←length'];omega)
  have limit := minimal_gated_join_limits_fellow_travel cvH gated hb bc hp hq
    (by rw [pLast,pFirst,D.symm a b,←length];omega) (by rw [qFirst,qLast,←length'];omega) shortest
  rw [pFirst,qFirst] at limit
  have tt : 2*δ<2*t := by dsimp [t];omega
  omega

/-- Truncating either incident leg cannot increase the excess. -/
theorem corner_bound_of_truncation {a a' b c' c : V} {K : ℕ}
    (left : D.d a a'+D.d a' b=D.d a b) (right : D.d b c'+D.d c' c=D.d b c)
    (bound : D.d a b+D.d b c≤D.d a c+K) :
    D.d a' b+D.d b c'≤D.d a' c'+K := by
  have first := D.triangle a a' c
  have second := D.triangle a' c' c
  omega

/-- A long middle leg prevents cancellation at one corner from
propagating through the next corner. -/
theorem corner_bound_across_long_leg (δ : ℕ) (hyp : Rips.FourPoint D δ)
    {a b c d : V} {A B : ℕ}
    (left : D.d a b+D.d b c≤D.d a c+A) (right : D.d b c+D.d c d≤D.d b d+B)
    (long : A+B+δ<2*D.d b c) :
    D.d a c+D.d c d≤D.d a d+B+δ := by
  have four := hyp a c b d
  omega

end WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts.minimal_gated_join_has_bounded_cancellation
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts.corner_bound_across_long_leg
