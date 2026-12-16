import WNGraphPairMonochromeAxes
import WNGraphPairCrossingForest

namespace WellNestedWordProblem.GraphPair.Whitehead.BoundaryCut
variable {B:Type} [DecidableEq B] (b:B→Bool)

theorem positive_exists (a:FreeGroup B):∃v,PositiveEnd b a v:=by
  by_cases one:a=1
  · subst a; exact ⟨firstSide b 1,0,fun j _=>by simp⟩
  let m:=FreeGroup.norm a+1
  refine ⟨firstSide b (a^m),m,?_⟩
  intro j hj
  induction j,hj using Nat.le_induction with
  | base=>rfl
  | succ n hn ih=>
    rw [pow_succ]
    have far:FreeGroup.norm a<FreeGroup.norm (a^n):=lt_of_lt_of_le (by dsimp [m] at hn;omega) (power_length one n)
    simpa only [firstSide,head_after _ _ far] using ih

theorem end_power {a:FreeGroup B} {v:Bool} (p:PositiveEnd b a v) (n:ℕ) (nz:0<n):PositiveEnd b (a^n) v:=by
  obtain ⟨k,h⟩:=p
  exact ⟨k,fun j hj=>by rw [←pow_mul];exact h _ (hj.trans (Nat.le_mul_of_pos_left j nz))⟩

theorem power_reflects {a:FreeGroup B} {v:Bool} (n:ℕ) (nz:0<n) (h:PositiveEnd b (a^n) v):PositiveEnd b a v:=by
  obtain ⟨u,p⟩:=positive_exists b a
  exact (end_unique (end_power b p n nz) h) ▸ p

theorem ends_iff_colors (a:FreeGroup B) {v u:Bool} (p:PositiveEnd b a v) (q:PositiveEnd b a⁻¹ u):
    EqualEnds b 1 a ↔ v=u:=by
  obtain ⟨m,h⟩:=p
  obtain ⟨n,k⟩:=q
  constructor
  · rintro ⟨r,eq⟩
    let j:=max r (max m n)
    have z:=eq j (le_max_left ..)
    simp only [one_mul] at z
    exact (h j (by dsimp [j];omega)).symm.trans (z.trans (k j (by dsimp [j];omega)))
  · rintro rfl
    exact ⟨max m n,fun j hj=>by simpa only [one_mul] using (h j (by omega)).trans (k j (by omega)).symm⟩

/-- Every nonzero integral power induces the same cut of the two
ends. Both signs of the exponent are allowed. -/
theorem zpow_flat [Finite B] (a:FreeGroup B) (n:ℤ) (nz:n≠0):EqualEnds b 1 (a^n) ↔ EqualEnds b 1 a:=by
  have nat_iff (x:FreeGroup B) (k:ℕ) (pos:0<k):EqualEnds b 1 (x^k)↔EqualEnds b 1 x:=by
    obtain ⟨v,p⟩:=positive_exists b x
    obtain ⟨u,q⟩:=positive_exists b x⁻¹
    have qi:PositiveEnd b (x^k)⁻¹ u:=by simpa only [inv_pow] using end_power b q k pos
    exact (ends_iff_colors b _ (end_power b p k pos) qi).trans (ends_iff_colors b _ p q).symm
  cases n with
  | ofNat k=>simpa only [Int.ofNat_eq_natCast,zpow_natCast] using nat_iff a k (Nat.pos_of_ne_zero (fun eq=>nz (by simp [eq])))
  | negSucc k=>simpa only [zpow_negSucc,←inv_pow] using (nat_iff a⁻¹ (k+1) (by omega)).trans (inverse_ends b 1 a)

theorem powers_one_color (a:FreeGroup B) (flat:EqualEnds b 1 a):
    ∃v,∀n:ℤ,n≠0 → PositiveEnd b (a^n) v ∧ PositiveEnd b (a^n)⁻¹ v:=by
  obtain ⟨v,p⟩:=positive_exists b a
  obtain ⟨u,q⟩:=positive_exists b a⁻¹
  obtain rfl: v=u:=(ends_iff_colors b a p q).mp flat
  refine ⟨v,?_⟩
  have both (k:ℕ) (pos:0<k):PositiveEnd b (a^k) v ∧ PositiveEnd b (a^k)⁻¹ v:=
    ⟨end_power b p k pos,by simpa only [inv_pow] using end_power b q k pos⟩
  rintro (k|k) nz
  · simpa only [Int.ofNat_eq_natCast,zpow_natCast] using both k (Nat.pos_of_ne_zero (fun eq=>nz (by simp [eq])))
  · simpa only [zpow_negSucc,inv_inv] using (both (k+1) (by omega)).symm

#print axioms zpow_flat
#print axioms powers_one_color
end WellNestedWordProblem.GraphPair.Whitehead.BoundaryCut
