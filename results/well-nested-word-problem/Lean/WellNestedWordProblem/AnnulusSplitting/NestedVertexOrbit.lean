import WellNestedWordProblem.AnnulusSplitting.PeriodicVertexSides
import WNGraphAlternatingStrips

/-! When the square translate of a periodic trace is disjoint and the
translating element has poles on opposite sides, the two parity
sequences of lifted shores are nested. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.RayBoundary

noncomputable section

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusNestedVertexOrbit {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G T : Type} [Fintype V] [DecidableEq V] [Group G] {ev : T → G}
variable {K : AbstractSimplicialComplex V} {v : Voltage K G} {m : Marking ev}

local notation "D" => liftedGraph v (1 : G)
local notation "O" => Geometry.wordDistance m
local notation "Vertex" => (V × Geometry.Schreier.Vertex (1 : G))
local notation "BoundaryAtOne" => Boundary (Geometry.wordDistance m) (1 : G)

/-- The regular deck permutation of vertices for an integer power. -/
def vertexDeckPower (g : G) (n : ℤ) : Equiv.Perm Vertex :=
  (Equiv.refl V).prodCongr (identityDeckSheet (g ^ n))

omit [Fintype V] [DecidableEq V] in
theorem vertexDeckPower_apply (g : G) (n : ℤ) (x : Vertex) :
    vertexDeckPower g n x = translateVertex (g ^ n) x := rfl

namespace LocallyShortestAxis

variable {a : G}

/-- The signed shore of the translate at an integer index. -/
def vertexSideOrbit (A : LocallyShortestAxis v a) (g : G) (s : Bool) (n : ℤ) : Set Vertex :=
  translateVertex (g ^ n)⁻¹ ⁻¹' A.vertexSide s

theorem vertexSideOrbit_zero (A : LocallyShortestAxis v a) (g : G) (s : Bool) :
    A.vertexSideOrbit g s 0 = A.vertexSide s := by
  ext x
  change translateVertex (g ^ (0 : ℤ))⁻¹ x ∈ A.vertexSide s ↔ x ∈ A.vertexSide s
  rw [zpow_zero, inv_one, translateVertex_one]

theorem vertexSideOrbit_shift (A : LocallyShortestAxis v a) (g : G) (s : Bool) (i k : ℤ) (x : Vertex) :
    vertexDeckPower g k x ∈ A.vertexSideOrbit g s (i + k) ↔ x ∈ A.vertexSideOrbit g s i := by
  change translateVertex (g ^ (i + k))⁻¹ (translateVertex (g ^ k) x) ∈ A.vertexSide s ↔
    translateVertex (g ^ i)⁻¹ x ∈ A.vertexSide s
  rw [← translateVertex_mul, ← zpow_neg, ← zpow_add, show -(i + k) + k = -i by omega, zpow_neg]

theorem vertexSideOrbit_eq_of_deck_shore (A : LocallyShortestAxis v a) {g : G} {k : ℤ}
    (B : LocallyShortestAxis v (MulAut.conj (g ^ k) a))
    (shore : regularCutSide v (MulAut.conj (g ^ k) a) B.shore = translateVertex (g ^ k)⁻¹ ⁻¹' regularCutSide v a A.shore)
    (s : Bool) : B.vertexSide s = A.vertexSideOrbit g s k :=
  A.vertexSide_eq_of_deck_shore B (g ^ k) shore s

/-- Every vertex lies in the sufficiently early shores and outside
the sufficiently late shores, when the translating poles lie on
opposite sides. -/
theorem vertexSideOrbit_tails_of_poles (A : LocallyShortestAxis v a)
    (P : AxisPoles m a) {g : G} (H : AxisPoles m g)
    (ambient : (D).Preconnected) (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    (δ : ℕ) (hyp : Geometry.Rips.FourPoint (Geometry.wordDistance m) δ) (apart : Disjoint P.points H.points)
    (s : Bool) (positive : H.positive ∈ A.idealSide m s) (negative : H.negative ∈ A.idealSide m (!s)) :
    ∀ x : Vertex,
      (∃ N : ℕ, ∀ n : ℕ, N ≤ n → x ∈ A.vertexSideOrbit g s (-(n : ℤ))) ∧
      (∃ N : ℕ, ∀ n : ℕ, N ≤ n → x ∉ A.vertexSideOrbit g s (n : ℤ)) := by
  let S := A.vertexSideOrbit g s
  have posH : H.positive ∈ H.points := mem_insert _ _
  have negH : H.negative ∈ H.points := mem_insert_of_mem _ (mem_singleton _)
  have follows {h : G} (live : Function.Injective (fun n : ℤ => h ^ n)) {p : BoundaryAtOne}
      (along : Shadows m (repr p) (fun n : ℕ => h ^ n)) (hp : p ∈ H.points) {i : Bool}
      (atSide : p ∈ A.idealSide m i) (x : Vertex) :
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n → translateVertex (h ^ n) x ∈ A.vertexSide i := by
    obtain ⟨N, late⟩ := A.eventually_vertexSide_of_shadowed_powers P ambient dim δ hyp live along
      (Set.disjoint_left.mp apart.symm hp) i atSide ((O).d 1 x.2.out)
    refine ⟨N, fun n hn => late n hn _ ?_⟩
    rw [translated_vertex_out]
    have dist := MullerSchupp.CenterGeometry.dist_translate m.norm (h ^ n) 1 x.2.out
    change (O).d (h ^ n * 1) (h ^ n * x.2.out) = (O).d 1 x.2.out at dist
    rw [mul_one] at dist
    exact dist.le
  have reverse : Function.Injective (fun k : ℤ => g⁻¹ ^ k) := by
    intro n k same
    exact H.live (by simpa using same)
  have earlier (x : Vertex) : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → x ∈ S (-(n : ℤ)) := by
    obtain ⟨N, near⟩ := follows H.live H.along posH positive x
    refine ⟨N, fun n hn => ?_⟩
    change translateVertex (g ^ (-(n : ℤ)))⁻¹ x ∈ A.vertexSide s
    rw [zpow_neg, inv_inv, zpow_natCast]
    exact near n hn
  have later (x : Vertex) : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → x ∉ S (n : ℤ) := by
    obtain ⟨N, near⟩ := follows reverse H.against negH negative x
    rw [A.vertexSide_not] at near
    refine ⟨N, fun n hn => ?_⟩
    change translateVertex (g ^ (n : ℤ))⁻¹ x ∉ A.vertexSide s
    rw [zpow_natCast, ← inv_pow]
    exact near n hn
  exact fun x => ⟨earlier x, later x⟩

set_option maxHeartbeats 800000 in
/-- Disjointness at a positive step gives decreasing inclusion for
all pairs of translates separated by that step. -/
theorem vertexSideOrbit_decreasing_of_disjoint_power (A : LocallyShortestAxis v a)
    (P : AxisPoles m a) {g : G} (H : AxisPoles m g)
    (ambient : (D).Preconnected) (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    (δ : ℕ) (hyp : Geometry.Rips.FourPoint (Geometry.wordDistance m) δ) (apart : Disjoint P.points H.points)
    (s : Bool) (positive : H.positive ∈ A.idealSide m s) (negative : H.negative ∈ A.idealSide m (!s))
    (step : ℕ) (nonzero : 0 < step)
    (disjoint : Disjoint A.trace (v.mapTotalSheet (translateIdentity (g ^ (step : ℤ))⁻¹) ⁻¹' A.trace)) :
    ∀ j : ℤ, A.vertexSideOrbit g s (j + step) ⊆ A.vertexSideOrbit g s j := by
  let S := A.vertexSideOrbit g s
  let α := boundaryAction m δ hyp
  have posH : H.positive ∈ H.points := mem_insert _ _
  have negH : H.negative ∈ H.points := mem_insert_of_mem _ (mem_singleton _)
  have tails := A.vertexSideOrbit_tails_of_poles P H ambient dim δ hyp apart s positive negative
  obtain ⟨B, shoreB, traceB, sidesB⟩ := A.exists_deck_translate_with_shore δ hyp dim (g ^ (step : ℤ))
  let Q := P.translatedBy δ hyp (g ^ (step : ℤ))
  let Hstep := H.positivePower nonzero.ne'
  have fixes (x : BoundaryAtOne) (hx : x ∈ H.points) : α (g ^ (step : ℤ)) x = x := by
    rw [zpow_natCast]
    exact Hstep.period_fixes δ hyp hx
  have apartQ : Disjoint H.points Q.points := by
    rw [AxisPoles.translatedBy_points, Set.disjoint_left]
    rintro y py ⟨x, px, rfl⟩
    have fixed := (α (g ^ (step : ℤ))).injective (fixes _ py)
    exact Set.disjoint_left.mp apart px (fixed ▸ py)
  have posB : H.positive ∈ B.idealSide m s := sidesB s ▸ ⟨H.positive, positive, fixes _ posH⟩
  have negB : H.negative ∈ B.idealSide m (!s) := sidesB (!s) ▸ ⟨H.negative, negative, fixes _ negH⟩
  have order := A.vertexSides_comparable_of_disjoint_traces B P Q ambient dim δ hyp
    (traceB.symm ▸ disjoint) s s ⟨positive, posB⟩ ⟨negative, negB⟩
    (Set.disjoint_left.mp apartQ posH) (Set.disjoint_left.mp apartQ negH)
  have sideB := A.vertexSideOrbit_eq_of_deck_shore B shoreB s
  have orderS : S 0 ⊆ S (step : ℤ) ∨ S (step : ℤ) ⊆ S 0 := by
    simpa only [S, A.vertexSideOrbit_zero, sideB] using order
  have move (i k : ℤ) (x : Vertex) : vertexDeckPower g k x ∈ S (i + k) ↔ x ∈ S i :=
    A.vertexSideOrbit_shift g s i k x
  have translateSubset {i j : ℤ} (h : S i ⊆ S j) (k : ℤ) : S (i + k) ⊆ S (j + k) := by
    intro x hx
    obtain ⟨y, rfl⟩ := (vertexDeckPower (V := V) g k).surjective x
    exact (move j k y).mpr (h ((move i k y).mp hx))
  have decreasing0 : S (step : ℤ) ⊆ S 0 := by
    rcases orderS with increasing | decreasing
    · obtain ⟨x, hx⟩ : (S 0).Nonempty := by
        change (A.vertexSideOrbit g s 0).Nonempty
        rw [A.vertexSideOrbit_zero]
        cases s
        · exact ⟨A.edge.val.2, A.edge.property.2.2⟩
        · exact ⟨A.edge.val.1, A.edge.property.2.1⟩
      have increasingEvery (j : ℤ) : S j ⊆ S (j + step) := by
        simpa only [zero_add, add_comm (step : ℤ) j] using translateSubset increasing j
      have all (n : ℕ) : x ∈ S ((step : ℤ) * (n : ℤ)) := by
        induction n with
        | zero => simpa using hx
        | succ n previous =>
          rw [Nat.cast_succ, mul_add, mul_one]
          exact increasingEvery _ previous
      obtain ⟨N, off⟩ := (tails x).2
      have inside : x ∈ S ((step * N : ℕ) : ℤ) := by
        rw [Nat.cast_mul]
        exact all N
      have large : N ≤ step * N := by
        have lower : 1 ≤ step := nonzero
        simpa only [one_mul] using Nat.mul_le_mul_right N lower
      exact (off (step * N) large inside).elim
    · exact decreasing
  intro j
  simpa only [zero_add, add_comm (step : ℤ) j] using translateSubset decreasing0 j

/-- If consecutive translates are disjoint, each vertex has a last
integer index at which it lies on the chosen shore. -/
theorem vertexSideOrbit_last_of_disjoint_translate (A : LocallyShortestAxis v a)
    (P : AxisPoles m a) {g : G} (H : AxisPoles m g)
    (ambient : (D).Preconnected) (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    (δ : ℕ) (hyp : Geometry.Rips.FourPoint (Geometry.wordDistance m) δ) (apart : Disjoint P.points H.points)
    (s : Bool) (positive : H.positive ∈ A.idealSide m s) (negative : H.negative ∈ A.idealSide m (!s))
    (disjoint : Disjoint A.trace (v.mapTotalSheet (translateIdentity g⁻¹) ⁻¹' A.trace)) :
    ∀ x : Vertex, ∃ last : ℤ, ∀ n, x ∈ A.vertexSideOrbit g s n ↔ n ≤ last := by
  have decreasing := A.vertexSideOrbit_decreasing_of_disjoint_power P H ambient dim δ hyp apart s positive negative
    1 (by decide) (by simpa only [Nat.cast_one, zpow_one] using disjoint)
  have antitone : Antitone (A.vertexSideOrbit g s) :=
    antitone_int_of_succ_le (by simpa only [Nat.cast_one] using decreasing)
  intro x
  obtain ⟨⟨M, on⟩, ⟨N, off⟩⟩ := A.vertexSideOrbit_tails_of_poles P H ambient dim δ hyp apart s positive negative x
  exact WellNestedWordProblem.GraphEnds.mem_antitone_int_iff_le_last antitone ⟨-(M : ℤ), on M le_rfl⟩ ⟨(N : ℤ), off N le_rfl⟩

set_option maxHeartbeats 800000 in
/-- If the square translate is disjoint, the even and odd sequences
of shores each have a last member at every vertex. -/
theorem vertexSideOrbit_thresholds_of_disjoint_square (A : LocallyShortestAxis v a)
    (P : AxisPoles m a) {g : G} (H : AxisPoles m g)
    (ambient : (D).Preconnected) (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    (δ : ℕ) (hyp : Geometry.Rips.FourPoint (Geometry.wordDistance m) δ) (apart : Disjoint P.points H.points)
    (s : Bool) (positive : H.positive ∈ A.idealSide m s) (negative : H.negative ∈ A.idealSide m (!s))
    (square : Disjoint A.trace (v.mapTotalSheet (translateIdentity (g ^ (2 : ℤ))⁻¹) ⁻¹' A.trace)) :
    ∀ x : Vertex, ∃ e o : ℤ, (∀ n, x ∈ A.vertexSideOrbit g s (2 * n) ↔ n ≤ e) ∧
      (∀ n, x ∈ A.vertexSideOrbit g s (2 * n + 1) ↔ n ≤ o) := by
  let S := A.vertexSideOrbit g s
  have tails := A.vertexSideOrbit_tails_of_poles P H ambient dim δ hyp apart s positive negative
  have decreasing (j : ℤ) : S (j + 2) ⊆ S j := by
    exact A.vertexSideOrbit_decreasing_of_disjoint_power P H ambient dim δ hyp apart s positive negative 2
      (by decide) square j
  intro x
  have threshold (r : ℤ) (lower : 0 ≤ r) (upper : r ≤ 1) :
      ∃ last : ℤ, ∀ n, x ∈ S (2 * n + r) ↔ n ≤ last := by
    have nested : Antitone (fun n : ℤ => S (2 * n + r)) :=
      antitone_int_of_succ_le fun n => by
        change S (2 * (n + 1) + r) ⊆ S (2 * n + r)
        rw [show 2 * (n + 1) + r = (2 * n + r) + 2 by omega]
        exact decreasing _
    obtain ⟨⟨M, on⟩, ⟨N, off⟩⟩ := tails x
    apply WellNestedWordProblem.GraphEnds.mem_antitone_int_iff_le_last nested
    · let k : ℤ := -((M : ℤ) + 1)
      let l : ℤ := -(2 * k + r)
      have cast : ((l.toNat : ℕ) : ℤ) = l := Int.toNat_of_nonneg (by dsimp [l, k]; omega)
      refine ⟨k, ?_⟩
      rw [show 2 * k + r = -(l.toNat : ℤ) by omega]
      exact on l.toNat (by dsimp [l, k] at cast; omega)
    · let l : ℤ := 2 * (N : ℤ) + r
      have cast : ((l.toNat : ℕ) : ℤ) = l := Int.toNat_of_nonneg (by dsimp [l]; omega)
      refine ⟨(N : ℤ), ?_⟩
      change x ∉ S l
      rw [← cast]
      exact off l.toNat (by dsimp [l] at cast; omega)
  obtain ⟨e, even⟩ := threshold 0 (by decide) (by decide)
  obtain ⟨o, odd⟩ := threshold 1 (by decide) (by decide)
  exact ⟨e, o, by simpa only [add_zero] using even, odd⟩

end LocallyShortestAxis

end

end WellNestedWordProblem.AnnulusSplitting.Tracks

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.LocallyShortestAxis.vertexSideOrbit_thresholds_of_disjoint_square
