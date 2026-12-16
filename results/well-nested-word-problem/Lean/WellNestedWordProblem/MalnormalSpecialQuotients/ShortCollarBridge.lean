import WellNestedWordProblem.MalnormalSpecialQuotients.GateTurnCancellation

/-! Backtracking across a short bridge forces fellow travel in
the two collars. Bounded overlap therefore controls this case,
without a lower bound on the length of the hyperplane segment. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts

open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex
open WellNestedWordProblem.MalnormalSpecialQuotients.Superconvex WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge
variable {V : Type} {D : Distance V}

theorem short_bridge_collar_cancellation
    (δ M S : ℕ) (hyp : Rips.FourPoint D δ) (geo : Geodesic D)
    {A B : Set V} (convA : Convex D A) (convB : Convex D B)
    (overlap : OverlapBound D A B (4*δ) M)
    {a b c d : V} (ha : a∈A) (hb : b∈A) (hc : c∈B) (hd : d∈B)
    (short : D.d b c≤S) :
    D.d a b+D.d b c+D.d c d≤D.d a d+(4*S+4*δ+2*M+4) := by
  obtain ⟨α,α₀,α₁,αlen⟩ := geo b a
  obtain ⟨β,β₀,β₁,βlen⟩ := geo b d
  obtain ⟨bridge,g₀,g₁,glen⟩ := geo b c
  obtain ⟨right,r₀,r₁,_⟩ := geo d c
  let i₀ := S+2*δ+1
  let i₁ := i₀+M+1
  have side_length : D.d c d≤D.d b c+β.n := by
    have tri := D.triangle c b d
    rwa [D.symm c b,←βlen] at tri
  have addLoss : α.n+β.n≤D.d a d+2*i₁ := by
    by_contra! tooMuch
    have tri₁ := D.triangle a d b
    have tri₂ := D.triangle b a d
    rw [D.symm a b,D.symm d b,←αlen,←βlen] at tri₁
    rw [←αlen,←βlen] at tri₂
    have sample (i : ℕ) (lo : i₀ ≤ i) (hi : i ≤ i₁) :
        α.v i∈Superconvex.neighborhood D A (4*δ)∩Superconvex.neighborhood D B (4*δ) := by
      have onA : i≤α.n := by omega
      have onB : i≤β.n := by omega
      have fellow_ := fellow hyp α β (α₀.trans β₀.symm) i onA onB
        (by rw [α₁,β₁];omega)
      have alphaA : α.v i∈A := by
        apply convA b hb a ha
        rw [←α₀,←α₁,α.from_first i onA,α.to_last i onA,α.endpoints]
        omega
      refine ⟨⟨α.v i,alphaA,by rw [D.refl]; omega⟩,?_⟩
      rcases triangle_near δ hyp β bridge right (β₀.trans g₀.symm)
        (β₁.trans r₀.symm) (g₁.trans r₁.symm) i onB with ⟨j,hj,near⟩|⟨j,hj,near⟩
      · have bounded := D.triangle b (bridge.v j) (β.v i)
        rw [←g₀,bridge.from_first j hj,D.symm (bridge.v j) (β.v i),g₀,
          ←β₀,β.from_first i onB] at bounded
        omega
      · have rightB : right.v j∈B := by
          apply convB d hd c hc
          rw [←r₀,←r₁,right.from_first j hj,right.to_last j hj,right.endpoints]
          omega
        have nearby := D.triangle (α.v i) (β.v i) (right.v j)
        exact ⟨right.v j,rightB,by omega⟩
    have stop := overlap _ (sample i₀ le_rfl (by omega)) _ (sample i₁ (by omega) le_rfl)
    rw [α.iso i₀ i₁ (by omega) (by omega)] at stop
    omega
  rw [D.symm a b,←αlen]
  dsimp [i₀,i₁] at addLoss
  omega

theorem long_or_short_collar_bridge (δ K M : ℕ) (hyp : Rips.FourPoint D δ) (geo : Geodesic D)
    {A B : Set V} (convA : Convex D A) (convB : Convex D B)
    (overlap : OverlapBound D A B (4*δ) M)
    {a b c d : V} (ha : a∈A) (hb : b∈A) (hc : c∈B) (hd : d∈B)
    (first : D.d a b+D.d b c≤D.d a c+K) (last : D.d b c+D.d c d≤D.d b d+K) :
    D.d a b+D.d b c+D.d c d≤D.d a d+(4*(2*K+δ)+4*δ+2*M+4) := by
  by_cases width : 2*K+δ<2*D.d b c
  · have final := corner_bound_across_long_leg δ hyp first last (by omega)
    omega
  · exact short_bridge_collar_cancellation δ M (2*K+δ) hyp geo convA convB overlap ha hb hc hd (by omega)

end WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts.long_or_short_collar_bridge
