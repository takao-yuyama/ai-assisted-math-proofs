import WellNestedWordProblem.AnnulusSplitting.ShiftedCrossing

/-! Only finitely many powers can move a periodic trace into a fixed
compact set if the two periods are independent. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron
open MullerSchupp.CenterGeometry (Marking)

noncomputable section

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusLocallyFiniteOrbit {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G T : Type} [Fintype V] [DecidableEq V] [Group G] {ev : T → G}
variable {K : AbstractSimplicialComplex V} {v : Voltage K G} {m : Marking ev}

local notation "O" => Geometry.wordDistance m
local notation "Vertex" => (V × Geometry.Schreier.Vertex (1 : G))

/-- The compact-set finiteness of the integer translates used in
Scott–Swarup's periodic pattern construction in §9. -/
theorem finite_deck_powers_meeting_compact {a g : G} (A : LocallyShortestAxis v a)
    (P : AxisPoles m a) (H : AxisPoles m g) (δ : ℕ) (hyp : Geometry.Rips.FourPoint (Geometry.wordDistance m) δ)
    (apart : Disjoint P.points H.points) {C : Set (CosetCover v (1 : G))} (compact : IsCompact C) :
    {n : ℤ | (C ∩ v.mapTotalSheet (translateIdentity (g ^ n)⁻¹) ⁻¹' A.trace).Nonempty}.Finite := by
  classical
  obtain ⟨F, covers⟩ := finite_active_vertices v 1 compact
  obtain ⟨R, nearPeriod, _⟩ := active_vertices_regular_trace_near_powers v a m A.finiteCut A.edge A.positions
  let size (y : Vertex) := (O).d 1 y.2.out
  let M := F.sup size
  let f (k : ℤ × ℤ) := g ^ k.1 * a ^ k.2
  have injective : Function.Injective f := by
    rintro ⟨n, j⟩ ⟨k, l⟩ equal
    change g ^ n * a ^ j = g ^ k * a ^ l at equal
    have same : g ^ (-k + n) = a ^ (l + -j) := by
      calc
        g ^ (-k + n) = g ^ (-k) * (g ^ n * a ^ j) * a ^ (-j) := by
          rw [zpow_add, zpow_neg a]
          group
        _ = g ^ (-k) * (g ^ k * a ^ l) * a ^ (-j) := by rw [equal]
        _ = a ^ (l + -j) := by
          rw [zpow_add, zpow_neg g]
          group
    have trivial := H.trivial_common_period_of_disjoint P δ hyp apart.symm _ _ same
    have zeroG : -k + n = 0 := H.live (by simpa only [zpow_zero] using trivial)
    have zeroA : l + -j = 0 := P.live (by simpa only [zpow_zero] using same.symm.trans trivial)
    exact Prod.ext (by omega) (by omega)
  let ball := (MullerSchupp.Treewidth.finiteBall m 1 (M + R)).toFinset
  have finiteKeys : (f ⁻¹' (ball : Set G)).Finite := ball.finite_toSet.preimage injective.injOn
  apply (finiteKeys.image Prod.fst).subset
  intro n hn
  obtain ⟨z, hzC, hzA⟩ := hn
  obtain ⟨y, hy, active⟩ := covers z hzC
  let h := g ^ n
  let w := translateVertex h⁻¹ y
  have wActive := (activeVertex_map_deck_iff v h⁻¹ z y).mpr active
  obtain ⟨j, bound⟩ := nearPeriod _ hzA w wActive
  have aligned : h * w.2.out = y.2.out := by
    change h * (translateVertex h⁻¹ y).2.out = y.2.out
    rw [translated_vertex_out, mul_inv_cancel_left]
  have moved : (O).d (h * a ^ j) (h * w.2.out) = (O).d (a ^ j) w.2.out :=
    MullerSchupp.CenterGeometry.dist_translate m.norm h (a ^ j) w.2.out
  rw [aligned] at moved
  have toAxis : (O).d y.2.out (h * a ^ j) ≤ R :=
    ((O).symm _ _).trans_le (moved.trans_le bound)
  have close : (O).d 1 (f (n, j)) ≤ M + R :=
    ((O).triangle _ y.2.out _).trans (Nat.add_le_add (Finset.le_sup (f := size) hy) toAxis)
  exact ⟨(n, j), List.mem_toFinset.mpr (MullerSchupp.Treewidth.contains_ball m 1 _ _ close), rfl⟩

end

end WellNestedWordProblem.AnnulusSplitting.Tracks

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.finite_deck_powers_meeting_compact
