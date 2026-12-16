import WellNestedWordProblem.AnnulusSplitting.PeriodicVertexSides

/-! The part of an axis frontier between the selected sides of two other
axes is finite when they agree on each boundary pole of the middle axis. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.RayBoundary

noncomputable section

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusFiniteVertexStrip {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G T : Type} [Fintype V] [DecidableEq V] [Group G] {ev : T → G}
variable {K : AbstractSimplicialComplex V} {v : Voltage K G} {m : Marking ev}

local notation "D" => liftedGraph v (1 : G)
local notation "O" => Geometry.wordDistance m
local notation "Vertex" => (V × Geometry.Schreier.Vertex (1 : G))

set_option maxHeartbeats 800000 in
/-- Finitely many edges of the middle frontier reach the selected
side of the previous axis and the opposite side of the next axis. -/
theorem finite_vertexStripFrontier_of_agreeing_poles {a b c : G}
    (A : LocallyShortestAxis v a) (B : LocallyShortestAxis v b) (C : LocallyShortestAxis v c)
    (P : AxisPoles m a) (Q : AxisPoles m b) (R : AxisPoles m c)
    (ambient : (D).Preconnected) (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    (δ : ℕ) (hyp : Geometry.Rips.FourPoint (Geometry.wordDistance m) δ)
    (apartB : Disjoint P.points Q.points) (apartC : Disjoint P.points R.points)
    (i j t : Bool)
    (posB : P.positive ∈ B.idealSide m t) (posC : P.positive ∈ C.idealSide m t)
    (negB : P.negative ∈ B.idealSide m (!t)) (negC : P.negative ∈ C.idealSide m (!t)) :
    {x : Vertex | ∃ y, (D).Adj x y ∧ ¬ (x ∈ A.vertexSide i ↔ y ∈ A.vertexSide i) ∧
      (x ∈ B.vertexSide j ∨ y ∈ B.vertexSide j) ∧
      (x ∉ C.vertexSide j ∨ y ∉ C.vertexSide j)}.Finite := by
  obtain ⟨L, edgeBound⟩ := exists_adjacent_label_bound v m
  obtain ⟨E, nearPeriod, _⟩ := active_vertices_regular_trace_near_powers v a m A.finiteCut A.edge A.positions
  have inPos : P.positive ∈ P.points := mem_insert _ _
  have inNeg : P.negative ∈ P.points := mem_insert_of_mem _ (mem_singleton _)
  have reverse : Function.Injective (fun k : ℤ => a⁻¹ ^ k) := by
    intro n k same
    exact P.live (by simpa using same)
  obtain ⟨NB, lastB⟩ := B.eventually_vertexSide_of_shadowed_powers Q ambient dim δ hyp P.live P.along
    (Set.disjoint_left.mp apartB inPos) t posB (E + L)
  obtain ⟨NC, lastC⟩ := C.eventually_vertexSide_of_shadowed_powers R ambient dim δ hyp P.live P.along
    (Set.disjoint_left.mp apartC inPos) t posC (E + L)
  obtain ⟨MB, firstB⟩ := B.eventually_vertexSide_of_shadowed_powers Q ambient dim δ hyp reverse P.against
    (Set.disjoint_left.mp apartB inNeg) (!t) negB (E + L)
  obtain ⟨MC, firstC⟩ := C.eventually_vertexSide_of_shadowed_powers R ambient dim δ hyp reverse P.against
    (Set.disjoint_left.mp apartC inNeg) (!t) negC (E + L)
  classical
  let powers := Finset.Icc (-(max MB MC : ℤ)) (max NB NC : ℤ)
  let length (k : ℤ) := (O).d 1 (a ^ k)
  apply (finite_label_ball (V := V) m (powers.sup length + E)).subset
  rintro x ⟨y, edge, different, start, finish⟩
  have front : x ∈ frontier D (regularCutSide v a A.shore) := by
    refine ⟨y, edge, fun same => different ?_⟩
    cases i
    · exact not_congr same
    · exact same
  obtain ⟨z, onTrace, active⟩ := (mem_frontier_iff_active_on_cutGeodesicTrace v 1 A.positions x).mp front
  obtain ⟨k, closeX⟩ := nearPeriod z onTrace x active
  have closeY : (O).d (a ^ k) y.2.out ≤ E + L :=
    ((O).triangle _ _ _).trans (Nat.add_le_add closeX (edgeBound edge))
  have closeX' : (O).d (a ^ k) x.2.out ≤ E + L := closeX.trans (Nat.le_add_right _ _)
  have impossible (s : Bool) (hxB : x ∈ B.vertexSide s) (hyB : y ∈ B.vertexSide s)
      (hxC : x ∈ C.vertexSide s) (hyC : y ∈ C.vertexSide s) : False := by
    by_cases equal : s = j
    · exact finish.elim (fun h => h (equal ▸ hxC)) (fun h => h (equal ▸ hyC))
    · have other := Bool.eq_not_of_ne equal
      rw [other, B.vertexSide_not] at hxB hyB
      exact start.elim hxB hyB
  have within : k ∈ powers := by
    apply Finset.mem_Icc.mpr
    cases k with
    | ofNat n =>
      change (O).d (a ^ (n : ℤ)) x.2.out ≤ E + L at closeX'
      change (O).d (a ^ (n : ℤ)) y.2.out ≤ E + L at closeY
      rw [zpow_natCast] at closeX' closeY
      have early : n < max NB NC := by
        by_contra! large
        have hB := (le_max_left NB NC).trans large
        have hC := (le_max_right NB NC).trans large
        exact impossible t (lastB n hB x closeX') (lastB n hB y closeY)
          (lastC n hC x closeX') (lastC n hC y closeY)
      change -(max MB MC : ℤ) ≤ (n : ℤ) ∧ (n : ℤ) ≤ (max NB NC : ℤ)
      exact ⟨by omega, by omega⟩
    | negSucc n =>
      have early : n + 1 < max MB MC := by
        by_contra! large
        have hB := (le_max_left MB MC).trans large
        have hC := (le_max_right MB MC).trans large
        exact impossible (!t) (firstB (n + 1) hB x (by simpa only [zpow_negSucc, inv_pow] using closeX'))
          (firstB (n + 1) hB y (by simpa only [zpow_negSucc, inv_pow] using closeY))
          (firstC (n + 1) hC x (by simpa only [zpow_negSucc, inv_pow] using closeX'))
          (firstC (n + 1) hC y (by simpa only [zpow_negSucc, inv_pow] using closeY))
      exact ⟨by omega, by omega⟩
  exact ((O).triangle 1 (a ^ k) x.2.out).trans (Nat.add_le_add (Finset.le_sup (f := length) within) closeX)

end

end WellNestedWordProblem.AnnulusSplitting.Tracks

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.finite_vertexStripFrontier_of_agreeing_poles
