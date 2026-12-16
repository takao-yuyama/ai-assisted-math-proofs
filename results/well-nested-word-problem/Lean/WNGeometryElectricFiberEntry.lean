import WNGeometryPeripheralJump
import WNGeometryRecenterPair

/-! A bounded electric geodesic's first peripheral step ends uniformly
near the ordinary ray to its target, whenever that same step can be
taken on geodesics to arbitrarily late ray vertices. -/
namespace WellNestedWordProblem.Geometry.ElectricAdmissible

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.Relative WellNestedWordProblem.Geometry.Electric WellNestedWordProblem.Geometry.Itineraries WellNestedWordProblem.Geometry.Layers
open WellNestedWordProblem.Geometry.RayBoundary WellNestedWordProblem.Geometry.Walls.Product Filter Set
attribute [local instance] Electric.Combing.toGroup

variable {G T J I : Type} [GroupLaw G] {ev : T → G} {A : Axes G J I}

private theorem translate_detour {P : Presentation A} {j : J} {x y h : G} {n : ℕ}
    (hh : Peripheral A j h) (p : Detour P j x y n) : Detour P j (h⁻¹ * x) (h⁻¹ * y) n := by
  induction p with
  | nil x => exact .nil _
  | @ordinary x y n c hc _ ih =>
    refine .ordinary c hc ?_
    change Detour P j ((h⁻¹ * x) * c) (h⁻¹ * y) n
    rwa [mul_assoc]
  | @peripheral x y n k d hd outside _ ih =>
    refine .peripheral k d hd (fun eq inside => outside eq ?_) ?_
    · have back := (P.subgroup j).mult hh inside
      change Peripheral A j (h * (h⁻¹ * x)) at back
      rwa [mul_inv_cancel_left] at back
    · change Detour P j ((h⁻¹ * x) * d) (h⁻¹ * y) n
      rwa [mul_assoc]

variable (m : Marking ev) (P : Presentation A) (sound : SoundReps A P)
variable (big : Powers.BigPowers A.gen) (embedded : HyperbolicallyEmbedded m P)
variable (C : ℕ) (hyp : Rips.FourPoint (wordDistance m) C)

local notation "O" => wordDistance m
local notation "E" => metric m P
local notation "Y" => Boundary O (1 : G)

include sound big embedded C hyp in
/-- An admissible electric path of bounded length starting in a
peripheral subgroup has its initial vertex near the ordinary geodesic
from the identity to its endpoint. -/
private theorem near_arc_of_peripheral_detour (j : J) (R : ℕ) :
    ∃ L : ℕ, ∀ {u v : G} {n : ℕ}, Peripheral A j u → n ≤ R →
      Detour (withMarking m P) j u v n → ∀ a : Arc O, a.first = 1 → a.last = v →
        ∃ i ≤ a.n, (O).d (a.v i) u ≤ L := by
  let H := peripheralSubgroup P j
  obtain ⟨Q, convex⟩ := (PeripheralQuasiconvex.peripheral_data m P sound big embedded j).1
  obtain ⟨M, bound⟩ := bounded_entry m P sound big embedded C hyp j R (Q + 2 * C)
  let t := M + Q + 1
  refine ⟨t + 2 * C, ?_⟩
  intro u v n hu length path a a0 av
  obtain ⟨b, bu, b0, bn⟩ := OrdinaryHyperbolicity.geodesic m u 1
  by_cases short : b.n < t
  · refine ⟨0, Nat.zero_le _, ?_⟩
    change (O).d a.first u ≤ _
    rw [a0, (O).symm, ← bn]
    omega
  have ht : t ≤ b.n := by omega
  have far : (O).d u (b.v t) = t := by rw [← bu, b.from_first t ht]
  obtain ⟨h, hh, near⟩ := convex b (bu.symm ▸ hu) (b0.symm ▸ H.one_mem) t ht
  obtain ⟨c, cu, cv, cn⟩ := OrdinaryHyperbolicity.geodesic m u v
  rcases triangle_near C hyp b.rev a c (by rw [Arc.rev_first, b0, a0])
      (by rw [Arc.rev_last, bu, cu]) (av.trans cv.symm) (b.n - t) (Nat.sub_le ..) with
    ⟨i, hi, nearA⟩ | ⟨i, hi, nearC⟩
  · change (O).d (b.v (b.n - (b.n - t))) (a.v i) ≤ 2 * C at nearA
    rw [Nat.sub_sub_self ht] at nearA
    refine ⟨i, hi, ?_⟩
    have tri := (O).triangle u (b.v t) (a.v i)
    rw [far, (O).symm u (a.v i)] at tri
    omega
  · change (O).d (b.v (b.n - (b.n - t))) (c.v i) ≤ 2 * C at nearC
    rw [Nat.sub_sub_self ht] at nearC
    let d := translateArc m h⁻¹ c
    have hsub : Peripheral A j h := hh
    have uSub : Peripheral A j (h⁻¹ * u) := (P.subgroup j).mult ((P.subgroup j).inverse hsub) hu
    have point : (O).d 1 (d.v i) ≤ Q + 2 * C := by
      change (O).d 1 (h⁻¹ * c.v i) ≤ _
      have dist : (O).d 1 (h⁻¹ * c.v i) = (O).d h (c.v i) := by
        simpa only [inv_mul_cancel] using translated m h⁻¹ h (c.v i)
      have tri := (O).triangle h (b.v t) (c.v i)
      rw [(O).symm h (b.v t)] at tri
      rw [dist]
      omega
    have small := bound (h⁻¹ * u) (h⁻¹ * v) uSub n length (translate_detour hsub path) d
      (congrArg (h⁻¹ * ·) cu) (congrArg (h⁻¹ * ·) cv) i hi point
    have dist : (O).d 1 (h⁻¹ * u) = (O).d h u := by
      simpa only [inv_mul_cancel] using translated m h⁻¹ h u
    have tri := (O).triangle u h (b.v t)
    rw [far, (O).symm u h, (O).symm h (b.v t)] at tri
    rw [dist] at small
    change M + Q + 1 ≤ _ at tri
    omega

include sound big embedded in
/-- A repeated first peripheral step stays uniformly near the ray
after recentering at the original initial vertex. -/
theorem near_ray_of_recurrent_peripheral_step (j : J) (R : ℕ) :
    ∃ L : ℕ, ∀ (g u : G) (x : Y), Peripheral A j u →
      (∀ N : ℕ, ∃ n ≥ N, ∃ s : Segment (graph m P).Adj E g ((repr x).pt n),
        1 ≤ (E).d g ((repr x).pt n) ∧ (E).d g ((repr x).pt n) ≤ R + 1 ∧ s.pt 1 = g * u) →
      ∃ i, (O).d ((repr (boundaryAction m C hyp g⁻¹ x)).pt i) u ≤ L := by
  obtain ⟨L, near⟩ := near_arc_of_peripheral_detour m P sound big embedded C hyp j R
  refine ⟨L + 2 * C, ?_⟩
  intro g u x hu recurrent
  let r := repr (boundaryAction m C hyp g⁻¹ x)
  let D := 3 * (O).d 1 g⁻¹ + 3 * C
  let K := (O).d 1 u + L
  obtain ⟨n, large, s, pos, short, first⟩ := recurrent (K + D)
  let v := g⁻¹ * (repr x).pt n
  obtain ⟨a, a0, av, _⟩ := OrdinaryHyperbolicity.geodesic m 1 v
  have path := geodesic_tail m P j g ((repr x).pt n) s 1 le_rfl pos
  rw [first, inv_mul_cancel_left] at path
  obtain ⟨i, hi, close⟩ := near hu (show (E).d g ((repr x).pt n) - 1 ≤ R by omega) path a a0 av
  have ia : (O).d 1 (a.v i) = i := by rw [← a0, a.from_first i hi]
  have small : i ≤ K := by
    have tri := (O).triangle 1 u (a.v i)
    rw [ia, (O).symm u (a.v i)] at tri
    dsimp [K]
    omega
  have within : (O).d a.last (r.seg n).last ≤ D := by
    change (O).d a.last (r.pt n) ≤ _
    rw [av, (O).symm]
    exact moved_track m C hyp g⁻¹ x n
  have fellowDist := fellow hyp a (r.seg n) (a0.trans r.start.symm) i hi
    (show i ≤ (r.seg n).n from by change i ≤ n; omega)
    (by change 2 * i + (O).d a.last (r.seg n).last ≤ a.n + n; omega)
  change (O).d (a.v i) (r.pt i) ≤ 2 * C at fellowDist
  refine ⟨i, ?_⟩
  have tri := (O).triangle (r.pt i) (a.v i) u
  rw [(O).symm (r.pt i) (a.v i)] at tri
  exact (tri.trans (Nat.add_le_add fellowDist close)).trans (by omega)

/-- A based ray returns arbitrarily late to this electric ball.
Its center is allowed to differ from the base of the ray. -/
def ReturnsInElectricBall (g : G) (R : ℕ) (x : Y) : Prop :=
  ∀ N : ℕ, ∃ n ≥ N, (E).d g ((repr x).pt n) ≤ R

theorem not_returns_in_electric_ball_zero (g : G) (x : Y) :
    ¬ ReturnsInElectricBall m P g 0 x := by
  intro returns
  obtain ⟨n, late, d⟩ := returns ((O).d 1 g + 1)
  obtain ⟨s⟩ := (geodesic_graph m P).segments g ((repr x).pt n)
  have last := s.finish
  change s.pt ((E).d g ((repr x).pt n)) = (repr x).pt n at last
  rw [Nat.le_zero.mp d, s.start] at last
  have rad := (repr x).rad n
  rw [← last] at rad
  omega

include sound big embedded C hyp in
/-- If the ray does not follow a peripheral coset through the center,
one electric first step can be chosen on geodesics to arbitrarily late
vertices of the ray. -/
theorem recurrent_electric_first_step (R : ℕ) (g : G) (x : Y)
    (not_along : ∀ (j : J) (D : ℕ), ∃ t, ∀ h ∈ peripheralSubgroup P j,
      D < (O).d ((repr x).pt t) (g * h))
    (returns : ReturnsInElectricBall m P g (R + 1) x) :
    ∃ u : G, ((O).d 1 u ≤ 1 ∨ ∃ j, Peripheral A j u) ∧
      ∀ N : ℕ, ∃ n ≥ N, ∃ s : Segment (graph m P).Adj E g ((repr x).pt n),
        1 ≤ (E).d g ((repr x).pt n) ∧ (E).d g ((repr x).pt n) ≤ R + 1 ∧ s.pt 1 = g * u := by
  classical
  let r := repr x
  choose time radius short using fun j => first_peripheral_bounded m P sound big embedded C hyp
    r.pt r.start r.iso g j (R + 1) (not_along j)
  let t := (P.tags.map time).sum
  let B := (P.tags.map radius).sum + 1
  let F := {u : G | u ∈ MullerSchupp.Treewidth.finiteBall m 1 B}
  have finite : F.Finite := List.finite_toSet _
  let StepAt (u : G) (n : ℕ) :=
    ((O).d 1 u ≤ 1 ∨ ∃ j, Peripheral A j u) ∧
      ∃ s : Segment (graph m P).Adj E g (r.pt n),
        1 ≤ (E).d g (r.pt n) ∧ (E).d g (r.pt n) ≤ R + 1 ∧ s.pt 1 = g * u
  have frequently : ∃ᶠ n in atTop, ∃ u ∈ F, StepAt u n := frequently_atTop.mpr (by
    intro N
    obtain ⟨n, late, cap⟩ := returns (N + t + (O).d 1 g + 1)
    obtain ⟨s⟩ := (geodesic_graph m P).segments g (r.pt n)
    have pos : 1 ≤ (E).d g (r.pt n) := by
      by_contra! zero
      have finish := s.finish
      change s.pt ((E).d g (r.pt n)) = r.pt n at finish
      rw [show (E).d g (r.pt n) = 0 from by omega, s.start] at finish
      have rad := r.rad n
      rw [← finish] at rad
      omega
    have step := (s.step 0 (show 0 < (E).d g (r.pt n) by omega)).2
    rw [s.start] at step
    rcases step with ⟨a, e⟩ | ⟨j, u, hu, e⟩
    · have small : (O).d 1 (ev a) ≤ 1 := by
        have letter := m.read_le [a]
        change m.norm.len (ev a * 1) ≤ 1 at letter
        change m.norm.len ((1 : G)⁻¹ * ev a) ≤ 1
        simpa only [mul_one, inv_one, one_mul] using letter
      refine ⟨n, by omega, ev a, ?_, Or.inl small, s, pos, cap, e⟩
      exact MullerSchupp.Treewidth.contains_ball m 1 (ev a) B (small.trans (by simp [B]))
    · have time_le : time j ≤ t :=
        List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem (P.allTags j))
      have dist := short j n (show time j ≤ n by omega) s pos cap u hu e
      have radius_le : radius j ≤ (P.tags.map radius).sum :=
        List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem (P.allTags j))
      have eq : (O).d g (g * u) = (O).d 1 u := by
        simpa only [mul_one] using translated m g 1 u
      rw [e] at dist
      change (O).d g (g * u) ≤ radius j at dist
      rw [eq] at dist
      refine ⟨n, by omega, u, ?_, Or.inr ⟨j, hu⟩, s, pos, cap, e⟩
      exact MullerSchupp.Treewidth.contains_ball m 1 u B (dist.trans (by dsimp [B]; omega)))
  obtain ⟨u, _, cofinal⟩ := finite.frequently_exists.mp frequently
  have later := frequently_atTop.mp cofinal
  obtain ⟨_, _, first⟩ := later 0
  exact ⟨u, first.1, fun N => by
    obtain ⟨n, hn, data⟩ := later N
    exact ⟨n, hn, data.2⟩⟩

theorem returns_of_recurrent_electric_first_step (R : ℕ) (g u : G) (x : Y)
    (recurrent : ∀ N : ℕ, ∃ n ≥ N, ∃ s : Segment (graph m P).Adj E g ((repr x).pt n),
      1 ≤ (E).d g ((repr x).pt n) ∧ (E).d g ((repr x).pt n) ≤ R + 1 ∧ s.pt 1 = g * u) :
    ReturnsInElectricBall m P (g * u) R x := by
  intro N
  obtain ⟨n, hn, s, pos, cap, first⟩ := recurrent N
  have length := s.exactDist 1 ((E).d g ((repr x).pt n)) pos le_rfl
  rw [first, s.finish] at length
  exact ⟨n, hn, length.trans_le (by omega)⟩

end WellNestedWordProblem.Geometry.ElectricAdmissible
