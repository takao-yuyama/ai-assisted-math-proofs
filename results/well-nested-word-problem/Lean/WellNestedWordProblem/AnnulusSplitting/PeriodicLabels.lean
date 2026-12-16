import WellNestedWordProblem.AnnulusSplitting.IdealDeck
import WellNestedWordProblem.AnnulusSplitting.AxisSides

/-! Uniform avoidance of a periodic union of word labels by rays
whose endpoints avoid the translates and the two poles. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set MullerSchupp.CenterGeometry WellNestedWordProblem.Geometry.RayBoundary WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.SequenceBoundary

attribute [local instance] WNPlane.projectInstance

variable {G T : Type} [Group G] {ev : T → G} {m : Marking ev}

local notation "O" => Geometry.wordDistance m
local notation "X" => Boundary (Geometry.wordDistance m) (1 : G)

private theorem eventually_large_power_labels {g : G}
    (live : Function.Injective (fun n : ℤ => g ^ n)) (R : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, R ≤ (O).d 1 (g ^ n) := by
  obtain ⟨N, far⟩ := powers_diverge m (metricGroup_injective_zpowers live) R
  refine ⟨N, fun n hn => ?_⟩
  have bound := far n hn
  change R ≤ (O).d 1 (letI := Geometry.Electric.Combing.toGroup G; g ^ n) at bound
  rwa [congrFun (metricGroup_npowers g) n] at bound

/-- Moving the first entry by at most L reduces the depth by at most L.
A point of a based ray close to a label of radius at least k+L has
index at least k. -/
private theorem depth_at_near_ray_point {p : X} {u : G} {j k L : ℕ}
    (close : (O).d ((repr p).pt j) u ≤ L) (far : k + L ≤ (O).d 1 u) :
    k ≤ j ∧ ∀ {y : G}, Deep O 1 (k + L) u y → Deep O 1 k ((repr p).pt j) y := by
  have norm := (O).triangle 1 ((repr p).pt j) u
  rw [(repr p).rad] at norm
  refine ⟨by omega, fun {y} depth => ?_⟩
  have bridge := (O).triangle ((repr p).pt j) u y
  unfold Deep at depth ⊢
  rw [(repr p).rad]
  omega

private theorem eventually_not_deep_powers_of_off_label_accumulation {g : G}
    (live : Function.Injective (fun n : ℤ => g ^ n)) {p : X}
    (along : Shadows m (repr p) (fun n : ℕ => g ^ n))
    {E : Set G} (off : p ∉ boundaryAccumulationOfLabels m E) :
    ∃ D N : ℕ, ∀ n ≥ N, ∀ y ∈ E, ¬ Deep O 1 D (g ^ n) y := by
  classical
  change ¬ (∀ k : ℕ, ∃ j ≥ k, ∃ y ∈ E, Deep O 1 k ((repr p).pt j) y) at off
  obtain ⟨k, misses⟩ := not_forall.mp off
  obtain ⟨L, tracks⟩ := along
  obtain ⟨N, grows⟩ := eventually_large_power_labels (m := m) live (k + L)
  refine ⟨k + L, N, fun n hn y hy depth => ?_⟩
  obtain ⟨j, close⟩ := tracks n
  exact misses ⟨j, (depth_at_near_ray_point close (grows n hn)).1, y, hy,
    (depth_at_near_ray_point close (grows n hn)).2 depth⟩

private theorem inverse_zpowers_injective {g : G} (live : Function.Injective (fun n : ℤ => g ^ n)) :
    Function.Injective (fun n : ℤ => g⁻¹ ^ n) := by
  intro i j eq
  exact live (by simpa only [inv_zpow, inv_inv] using congrArg (fun b : G => b⁻¹) eq)

/-- If the repelling pole is outside the accumulation of E, every
sufficiently large positive translate of E has arbitrarily large
prescribed depth against the attracting ray, uniformly over E. -/
private theorem eventually_deep_translated_labels {g : G}
    (live : Function.Injective (fun n : ℤ => g ^ n))
    {p q : X} (along : Shadows m (repr p) (fun n : ℕ => g ^ n))
    (against : Shadows m (repr q) (fun n : ℕ => g⁻¹ ^ n))
    {E : Set G} (off : q ∉ boundaryAccumulationOfLabels m E) (k : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ j ≥ k, ∀ y ∈ E, Deep O 1 k ((repr p).pt j) (g ^ n * y) := by
  obtain ⟨D, M, shallow⟩ := eventually_not_deep_powers_of_off_label_accumulation
    (inverse_zpowers_injective live) against off
  obtain ⟨L, tracks⟩ := along
  obtain ⟨N, grows⟩ := eventually_large_power_labels (m := m) live (D + (k + L))
  refine ⟨max M N, fun n hn => ?_⟩
  have big := grows n ((Nat.le_max_right M N).trans hn)
  obtain ⟨j, close⟩ := tracks n
  have transfer := depth_at_near_ray_point close (show k + L ≤ (O).d 1 (g ^ n) by omega)
  refine ⟨j, transfer.1, fun y hy => transfer.2 ?_⟩
  let u := g ^ n
  have shallow' : ¬ Deep O 1 D u⁻¹ y := by
    dsimp only [u]
    rw [← inv_pow]
    exact shallow n ((Nat.le_max_left M N).trans hn) y hy
  have shift (a b c : G) : (O).d (a * b) (a * c) = (O).d b c :=
    MullerSchupp.CenterGeometry.dist_translate m.norm a b c
  have first : (O).d u (u * y) = (O).d 1 y := by simpa only [mul_one] using shift u 1 y
  have next : (O).d 1 (u * y) = (O).d u⁻¹ y := by simpa only [mul_inv_cancel] using shift u u⁻¹ y
  have invNorm : (O).d 1 u⁻¹ = (O).d 1 u := by
    rw [← (O).symm u 1]
    simpa only [mul_one, mul_inv_cancel] using (shift u 1 u⁻¹).symm
  change Deep O 1 (k + L) u (u * y)
  change D + (k + L) ≤ (O).d 1 u at big
  unfold Deep at shallow' ⊢
  rw [invNorm] at shallow'
  rw [first, next]
  omega

/-- Two distinct boundary rays have bounded mutual depth on their tails. -/
private theorem exists_no_deep_between_distinct_rays (δ : ℕ) (hyp : Geometry.Rips.FourPoint O δ)
    {p x : X} (different : p ≠ x) :
    ∃ k : ℕ, ∀ i ≥ k, ∀ j ≥ k, ¬ Deep O 1 k ((repr p).pt i) ((repr x).pt j) := by
  by_contra! near
  have each (n : ℕ) : Close p x n := by
    obtain ⟨i, hi, j, hj, witness⟩ := near (n + 2 * δ)
    -- On a based ray, any two points at these indices are already deep.
    have sameRay (r : Ray O 1) {l a b : ℕ} (ha : l ≤ a) (hb : l ≤ b) :
        Deep O 1 l (r.pt a) (r.pt b) := by
      unfold Deep
      rw [r.rad, r.rad]
      rcases le_total a b with ab | ba
      · rw [r.iso a b ab]; omega
      · rw [(O).symm, r.iso b a ba]; omega
    refine ⟨n + 2 * δ, fun a b ha hb => ?_⟩
    have high : n + 2 * δ = (n + δ) + δ := by omega
    have mid := deep_comp δ hyp 1 _ _ _ (n + δ)
      (high ▸ sameRay (repr p) ha hi) (high ▸ witness)
    have last : Deep O 1 (n + δ) ((repr x).pt j) ((repr x).pt b) :=
      sameRay (repr x) (by omega) (by omega)
    exact deep_comp δ hyp 1 _ _ _ n mid last
  apply different
  rw [← point_repr p, ← point_repr x]
  exact Quotient.sound ⟨2 * δ, fun n => synchronized δ hyp (repr p) (repr x) n (each n)⟩

private theorem eventually_outside_positive_label_translates (δ : ℕ) (hyp : Geometry.Rips.FourPoint O δ)
    {g : G} (live : Function.Injective (fun n : ℤ => g ^ n)) {p q x : X}
    (along : Shadows m (repr p) (fun n : ℕ => g ^ n))
    (against : Shadows m (repr q) (fun n : ℕ => g⁻¹ ^ n))
    {E : Set G} (off : q ∉ boundaryAccumulationOfLabels m E) (different : p ≠ x) :
    ∃ N k : ℕ, ∀ n ≥ N, ∀ j ≥ k, (repr x).pt j ∉ ((g ^ n * ·) '' E) := by
  obtain ⟨k, far⟩ := exists_no_deep_between_distinct_rays δ hyp different
  obtain ⟨N, depth⟩ := eventually_deep_translated_labels live along against off k
  refine ⟨N, k, fun n hn j hj on => ?_⟩
  obtain ⟨i, hi, uniform⟩ := depth n hn
  obtain ⟨y, hy, same⟩ := on
  exact far i hi j hj (same ▸ uniform y hy)

/-- Deep enough points on a boundary ray lie outside the entire
periodic union of E if the ray's endpoint avoids each translated
accumulation set and if neither pole belongs to the accumulation of E. -/
theorem eventually_outside_periodic_labels (δ : ℕ) (hyp : Geometry.Rips.FourPoint O δ)
    {g : G} (H : AxisPoles m g) {E : Set G}
    (positive : H.positive ∉ boundaryAccumulationOfLabels m E)
    (negative : H.negative ∉ boundaryAccumulationOfLabels m E)
    {x : X} (offH : x ∉ H.points)
    (outside : ∀ i : ℤ, x ∉ boundaryAccumulationOfLabels m ((g ^ i * ·) '' E)) :
    ∃ R : ℕ, ∀ j ≥ R, (repr x).pt j ∉ ⋃ i : ℤ, ((g ^ i * ·) '' E) := by
  classical
  have p : H.positive ≠ x := fun eq => offH (eq ▸ mem_insert _ _)
  have q : H.negative ≠ x := fun eq => offH (eq ▸ mem_insert_of_mem _ (mem_singleton _))
  obtain ⟨N, a, avoidsPos⟩ :=
    eventually_outside_positive_label_translates δ hyp H.live H.along H.against negative p
  have back : Shadows m (repr H.positive) (fun n : ℕ => (g⁻¹)⁻¹ ^ n) := by
    simpa only [inv_inv] using H.along
  obtain ⟨M, b, avoidsNeg⟩ := eventually_outside_positive_label_translates
    δ hyp (inverse_zpowers_injective H.live) H.against back positive q
  have individual (i : ℤ) : ∃ d : ℕ, ∀ j ≥ d, (repr x).pt j ∉ ((g ^ i * ·) '' E) := by
    have off := outside i
    change ¬ (∀ k : ℕ, ∃ j ≥ k, ∃ y ∈ ((g ^ i * ·) '' E), Deep O 1 k ((repr x).pt j) y) at off
    obtain ⟨d, bound⟩ := not_forall.mp off
    refine ⟨d, fun j hj on => bound ⟨j, hj, (repr x).pt j, on, ?_⟩⟩
    unfold Deep
    rw [(O).refl, (repr x).rad]
    omega
  choose d avoids using individual
  let I := Finset.Icc (-(M : ℤ)) (N : ℤ)
  let R := max (max a b) (I.sup d)
  refine ⟨R, fun j hj on => ?_⟩
  obtain ⟨i, on⟩ := mem_iUnion.mp on
  change max (max a b) (I.sup d) ≤ j at hj
  by_cases hi : (N : ℤ) ≤ i
  · have cast : (i.toNat : ℤ) = i := Int.toNat_of_nonneg (by omega)
    apply avoidsPos i.toNat (by omega) j (by omega)
    simpa only [← zpow_natCast, cast] using on
  by_cases lo : i ≤ -(M : ℤ)
  · let n := (-i).toNat
    have cast : (n : ℤ) = -i := Int.toNat_of_nonneg (by omega)
    have eq : g ^ i = g⁻¹ ^ n := by rw [← zpow_natCast, inv_zpow, cast, ← zpow_neg, neg_neg]
    apply avoidsNeg n (by omega) j (by omega)
    rwa [eq] at on
  have inI : i ∈ I := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have le : d i ≤ I.sup d := Finset.le_sup (f := d) inI
  exact avoids i j (by omega) on

end WellNestedWordProblem.AnnulusSplitting.Tracks

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.eventually_outside_periodic_labels
