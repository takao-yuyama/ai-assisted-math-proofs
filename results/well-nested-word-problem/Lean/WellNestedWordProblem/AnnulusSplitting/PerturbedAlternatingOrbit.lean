import WellNestedWordProblem.AnnulusSplitting.PerturbedPeriodAccounting
import WellNestedWordProblem.AnnulusSplitting.PositionedCrossing

/-! Preserving shared-edge orders retains the parity thresholds of
the alternating boundary. A transverse crossing against the preceding
translate supplies a face of the clipped boundary. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron

noncomputable section

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusPerturbedAlternatingOrbit {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G : Type} [Fintype V] [DecidableEq V] [Group G]
variable {K : AbstractSimplicialComplex V} {v : Voltage K G} {a : G}
variable {S : Set (V × Geometry.Schreier.Vertex a)}

local notation "Cover" => CosetCover v (1 : G)
local notation "U" => regularCutSide v a S
local notation "π" => projectRegularCutEdge v a

@[simp] theorem periodicCutSide_one (p : CutEdge v a S → EdgePosition) (i : Bool) :
    periodicCutSide p 1 i = cutGeodesicSide v 1 (p ∘ π) i := by
  ext z
  obtain ⟨x, sheet⟩ := z
  induction sheet using Quotient.inductionOn with
  | _ k =>
    change (⟨x, Geometry.Schreier.vertex 1 (1 * k)⟩ : Cover) ∈ cutGeodesicSide v 1 (p ∘ π) i ↔ _
    rw [one_mul]
    rfl


/-- The closure of one deck-pulled side is the complement of the
opposite open side. -/
theorem closure_periodicCutSide_eq_compl_opposite
    (dim : ∀ F ∈ K.faces, F.card ≤ 3) (p : CutEdge v a S → EdgePosition) (g : G) (i : Bool) :
    closure (periodicCutSide p g i) = (periodicCutSide p g (!i))ᶜ := by
  let E : CutEdge v 1 (translateVertex g ⁻¹' U) ≃ RegularCutEdge v a S :=
    sheetCutEdgeEquiv v 1 (identityDeckSheet g) (identityDeckSheet_action g)
  have side (j : Bool) : periodicCutSide p g j = cutGeodesicSide v 1 ((p ∘ π) ∘ E) j :=
    cutGeodesicSide_deckPullback (p ∘ π) g dim j
  rw [side i, side (!i)]
  exact closure_cutGeodesicSide_eq_compl_opposite ((p ∘ π) ∘ E) dim i

/-- At most one of the two closed sides can lie inside a proper set. -/
theorem periodicCutSide_sign_eq_of_closed_sides_subset
    (dim : ∀ F ∈ K.faces, F.card ≤ 3) (p : CutEdge v a S → EdgePosition) (g : G)
    {i j : Bool} {M : Set Cover} (proper : M ≠ univ)
    (left : closure (periodicCutSide p g i) ⊆ M)
    (right : closure (periodicCutSide p g j) ⊆ M) : i = j := by
  classical
  by_contra different
  have opposite := Bool.eq_not_of_ne (Ne.symm different)
  apply proper (eq_univ_of_forall fun x => ?_)
  by_cases inside : x ∈ closure (periodicCutSide p g i)
  · exact left inside
  · rw [closure_periodicCutSide_eq_compl_opposite dim p g i, mem_compl_iff] at inside
    exact right (subset_closure (opposite.symm ▸ not_not.mp inside))

/-- A positive period-two nesting and its last indices in both parity
classes survive a repositioning that preserves strict shared-edge
orders. -/
theorem periodicCutSide_alternating_thresholds_of_preserved_nesting
    (dim : ∀ F ∈ K.faces, F.card ≤ 3) {p q : CutEdge v a S → EdgePosition}
    (g : G) (i : Bool)
    (preserves : ∀ (u w : G) (k l : Bool), closure (periodicCutSide p u k) ⊆ periodicCutSide p w l →
      closure (periodicCutSide q u k) ⊆ periodicCutSide q w l)
    (oldNested : ∀ n : ℤ, closure (periodicCutSide p (g ^ (n + 2))⁻¹ i) ⊆ periodicCutSide p (g ^ n)⁻¹ i)
    (oldLast : ∀ x : Cover, ∃ e o : ℤ,
      (∀ n : ℤ, x ∈ periodicCutSide p (g ^ (2 * n))⁻¹ i ↔ n ≤ e) ∧
      (∀ n : ℤ, x ∈ periodicCutSide p (g ^ (2 * n + 1))⁻¹ i ↔ n ≤ o)) :
    (∀ n : ℤ, closure (periodicCutSide q (g ^ (n + 2))⁻¹ i) ⊆ periodicCutSide q (g ^ n)⁻¹ i) ∧
    (∀ x : Cover, ∃ e o : ℤ,
      (∀ n : ℤ, x ∈ periodicCutSide q (g ^ (2 * n))⁻¹ i ↔ n ≤ e) ∧
      (∀ n : ℤ, x ∈ periodicCutSide q (g ^ (2 * n + 1))⁻¹ i ↔ n ≤ o)) := by
  let Q (n : ℤ) := periodicCutSide q (g ^ n)⁻¹ i
  have nested (n : ℤ) : closure (Q (n + 2)) ⊆ Q n := preserves _ _ _ _ (oldNested n)
  refine ⟨nested, fun x => ?_⟩
  have tail (r : ℤ)
      (original : ∀ z : Cover, ∃ last : ℤ, ∀ n : ℤ,
        z ∈ periodicCutSide p (g ^ (2 * n + r))⁻¹ i ↔ n ≤ last) :
      ∃ last : ℤ, ∀ n : ℤ, x ∈ Q (2 * n + r) ↔ n ≤ last := by
    apply periodicCutSide_last_of_nested dim (fun n => (g ^ (2 * n + r))⁻¹) i original _ x
    apply antitone_int_of_succ_le
    intro n
    change Q (2 * (n + 1) + r) ⊆ Q (2 * n + r)
    rw [show 2 * (n + 1) + r = (2 * n + r) + 2 by omega]
    exact subset_closure.trans (nested _)
  obtain ⟨e, ev⟩ := tail 0 (fun z => by
    obtain ⟨e, _, ev, _⟩ := oldLast z
    exact ⟨e, by simpa only [add_zero] using ev⟩)
  obtain ⟨o, od⟩ := tail 1 (fun z => by
    obtain ⟨_, o, _, od⟩ := oldLast z
    exact ⟨o, od⟩)
  exact ⟨e, o, by simpa only [add_zero] using ev, od⟩

set_option maxHeartbeats 1250000 in
/-- A transverse crossing with the preceding translate belongs to both
pieces of the alternating boundary at indices minus one and zero. -/
theorem periodicCutSide_previous_cross_has_clipped_corner
    (dim : ∀ F ∈ K.faces, F.card ≤ 3) (p : CutEdge v a S → EdgePosition)
    (g : G) (i : Bool)
    (nested : ∀ n : ℤ, closure (periodicCutSide p (g ^ (n + 2))⁻¹ i) ⊆ periodicCutSide p (g ^ n)⁻¹ i)
    {f : CoverCell v 1 3}
    (cross :
      let E : CutEdge v 1 (translateVertex g ⁻¹' U) ≃ RegularCutEdge v a S :=
        sheetCutEdgeEquiv v 1 (identityDeckSheet g) (identityDeckSheet_action g)
      cutFaceChordsCross v 1 (p ∘ π) ((p ∘ π) ∘ E) f) :
    let D := fun n : ℤ => periodicCutSide p (g ^ n)⁻¹ i
    ∃ z, z ∈ clippedShoreBoundary D (-1) ∩ clippedShoreBoundary D 0 ∧
      z ∈ range (f.realization (by decide)) ∧
      ∀ u : f.base.val, activeVertex v 1 z (liftedCellVertex v 1 f u) := by
  let E : CutEdge v 1 (translateVertex g ⁻¹' U) ≃ RegularCutEdge v a S :=
    sheetCutEdgeEquiv v 1 (identityDeckSheet g) (identityDeckSheet_action g)
  let D (n : ℤ) := periodicCutSide p (g ^ n)⁻¹ i
  obtain ⟨y, both, active⟩ := cutFaceChordsCross.exists_projective_trace_point_active
    v 1 (p ∘ π) ((p ∘ π) ∘ E) cross
  let z := f.realization (by decide) y
  have zero : D 0 = cutGeodesicSide v 1 (p ∘ π) i := by
    simp only [D, zpow_zero, inv_one, periodicCutSide_one]
  have before : D (-1) = cutGeodesicSide v 1 ((p ∘ π) ∘ E) i := by
    dsimp only [D]
    rw [zpow_neg_one, inv_inv]
    exact cutGeodesicSide_deckPullback (p ∘ π) g dim i
  have hitZero : z ∈ closure (D 0) \ D 0 := by
    rw [zero, closure_cutGeodesicSide_sdiff_eq_trace (p ∘ π) dim i]
    exact both.1
  have hitBefore : z ∈ closure (D (-1)) \ D (-1) := by
    rw [before, closure_cutGeodesicSide_sdiff_eq_trace ((p ∘ π) ∘ E) dim i]
    exact both.2
  have time : (-1 : ℤ) + 1 = 0 := by norm_num
  have joint : z ∈ clippedShoreBoundary D (-1) ∩ clippedShoreBoundary D 0 := by
    simpa only [time] using mem_consecutive_clipped_boundaries D nested (-1) hitBefore (time.symm ▸ hitZero)
  exact ⟨z, joint, ⟨y, rfl⟩, active⟩

end

end WellNestedWordProblem.AnnulusSplitting.Tracks

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.periodicCutSide_alternating_thresholds_of_preserved_nesting
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.periodicCutSide_previous_cross_has_clipped_corner
