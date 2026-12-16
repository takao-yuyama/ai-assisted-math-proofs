import WellNestedWordProblem.AnnulusSplitting.PerturbedSideNesting
import WellNestedWordProblem.AnnulusSplitting.CutJointStationarity

/-! Finite cut coordinates give uniform control of the strict nesting
relations among all deck translates during a perturbation. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set Filter WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron
open scoped Topology

noncomputable section

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusAffineDeckNesting {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G : Type} [Fintype V] [DecidableEq V] [Group G]
variable {K : AbstractSimplicialComplex V} {v : Voltage K G} {a : G}
variable {S : Set (V × Geometry.Schreier.Vertex a)}

local notation "U" => regularCutSide v a S
local notation "π" => projectRegularCutEdge v a

/-- The open side in the pullback of the regular positioned cut by a
deck transformation. -/
abbrev periodicCutSide (p : CutEdge v a S → EdgePosition) (g : G) (i : Bool) : Set (CosetCover v 1) :=
  v.mapTotalSheet (translateIdentity g) ⁻¹' cutGeodesicSide v 1 (p ∘ π) i

omit [Fintype V] in
private theorem cutCoordinate_deck_projected (p : CutEdge v a S → EdgePosition) (g : G)
    (e : CutEdge v 1 (translateVertex g ⁻¹' U)) :
    let E : CutEdge v 1 (translateVertex g ⁻¹' U) ≃ RegularCutEdge v a S :=
      sheetCutEdgeEquiv v 1 (identityDeckSheet g) (identityDeckSheet_action g)
    cutCoordinate v 1 e (p (π (E e))) = cutCoordinate v a (π (E e)) (p (π (E e))) := by
  let E : CutEdge v 1 (translateVertex g ⁻¹' U) ≃ RegularCutEdge v a S :=
      sheetCutEdgeEquiv v 1 (identityDeckSheet g) (identityDeckSheet_action g)
  change cutCoordinate v 1 e (p (π (E e))) = cutCoordinate v a (π (E e)) (p (π (E e)))
  have deck : cutCoordinate v 1 e (p (π (E e))) = cutCoordinate v 1 (E e) (p (π (E e))) :=
    cutCoordinate_sheetCutEdgeEquiv v 1 (identityDeckSheet g) (identityDeckSheet_action g) e _
  exact deck.trans (cutCoordinate_mapSheet v (identityCosetToCoset a) (identityCosetToCoset_equivariant a) (E e) _)

set_option maxHeartbeats 900000 in
/-- A single change of coordinates preserving strict order in the cyclic
cover preserves every nesting relation between translated sides. -/
theorem periodicCutSide_nesting_of_preserved_order
    (dim : ∀ F ∈ K.faces, F.card ≤ 3) {p q : CutEdge v a S → EdgePosition}
    (order : ∀ e d, cutCoordinate v a e (p e) < cutCoordinate v a d (p d) →
      cutCoordinate v a e (q e) < cutCoordinate v a d (q d))
    (g h : G) (i j : Bool)
    (nested : closure (periodicCutSide p g i) ⊆ periodicCutSide p h j) :
    closure (periodicCutSide q g i) ⊆ periodicCutSide q h j := by
  let pull (k : G) : CutEdge v 1 (translateVertex k ⁻¹' U) ≃ RegularCutEdge v a S :=
    sheetCutEdgeEquiv v 1 (identityDeckSheet k) (identityDeckSheet_action k)
  have side (r : CutEdge v a S → EdgePosition) (k : G) (l : Bool) :
      periodicCutSide r k l = cutGeodesicSide v 1 ((r ∘ π) ∘ pull k) l :=
    cutGeodesicSide_deckPullback (r ∘ π) k dim l
  rw [side p g i, side p h j] at nested
  rw [side q g i, side q h j]
  refine closure_cutGeodesicSide_subset_of_preserved_cutOrder dim i j ?_ nested
  intro e d _
  have project (r : CutEdge v a S → EdgePosition) (k : G) (x : CutEdge v 1 (translateVertex k ⁻¹' U)) :
      cutCoordinate v 1 x (((r ∘ π) ∘ pull k) x) =
        cutCoordinate v a (π (pull k x)) (r (π (pull k x))) :=
    cutCoordinate_deck_projected r k x
  rw [project p g e, project p h d, project q g e, project q h d]
  exact ⟨order _ _, order _ _⟩

omit [Fintype V] in
private theorem CutChart.finite_vertices (c : CutChart v a) :
    {x | c.HasVertex x}.Finite := by
  cases c with
  | vertex x => exact finite_singleton x
  | @edge x y _ => exact (finite_singleton y).insert x
  | face f =>
    apply (Set.finite_range (liftedCellVertex v a f)).subset
    rintro x ⟨member, sheet⟩
    exact ⟨⟨x.1, member⟩, Prod.ext rfl sheet⟩

/-- A monochromatic chart belongs to that geometric side at any placement. -/
theorem CutChart.realize_mem_side_of_all_vertices {S : Set (V × Geometry.Schreier.Vertex a)}
    (p : CutEdge v a S → EdgePosition) (i : Bool) (c : CutChart v a) (t : c.Param)
    (all : ∀ x, c.HasVertex x → x ∈ cutVertexSide a S i) :
    c.realize t ∈ cutGeodesicSide v a p i := by
  classical
  cases c with
  | vertex x =>
    exact (vertex_mem_cutGeodesicSide_iff v a p i x).mpr (all x rfl)
  | @edge x y adj =>
    have left := all x (Or.inl rfl)
    have right := all y (Or.inr rfl)
    apply (realize_mem_cutGeodesicSide_iff v a p i (.edge adj) t).mpr
    cases i
    · change x ∉ S at left
      change y ∉ S at right
      norm_num [onCutSide, CutChart.level, cutGraphEdgeLevel, left, right]
    · change x ∈ S at left
      change y ∈ S at right
      norm_num [onCutSide, CutChart.level, cutGraphEdgeLevel, left, right]
  | face f =>
    have colour (x : f.base.val) : liftedCellVertex v a f x ∈ cutVertexSide a S i :=
      all _ ⟨x.property, rfl⟩
    have absent : ¬ Nonempty ((cutNormalType v a S).faceGerms f) := by
      rintro ⟨⟨g, hg⟩⟩
      have inc : (cutEdgeCell v a S g.vertex).Incidence f := hg ▸ g.property
      obtain ⟨x, y, hx, hy⟩ := (cutEdgeCell_incident_iff v a S).mp inc
      cases i
      · exact (colour x) (hx.symm ▸ g.vertex.property.2.1)
      · exact g.vertex.property.2.2 (hy ▸ colour y)
    apply (realize_mem_cutGeodesicSide_iff v a p i (.face f) t).mpr
    change onCutSide i (cutFaceLevel v a p f t)
    unfold cutFaceLevel
    rw [dite_eq_right absent]
    cases i
    · have nonempty : f.base.val.Nonempty :=
        Finset.card_pos.mp (f.base.property.2.symm ▸ (by decide : 0 < 3))
      obtain ⟨x, hx⟩ := nonempty
      have notAll : ¬ ∀ y : f.base.val, liftedCellVertex v a f y ∈ S :=
        fun every => (colour ⟨x, hx⟩) (every ⟨x, hx⟩)
      rw [ite_eq_right notAll]
      norm_num [onCutSide]
    · have allIn : ∀ x : f.base.val, liftedCellVertex v a f x ∈ S := colour
      norm_num [onCutSide, allIn]

/-- In a nested family of positioned cuts, the last-index property on
vertices implies that property at every point of the cover. -/
theorem cutGeodesicSides_last_of_vertex_thresholds
    (dim : ∀ F ∈ K.faces, F.card ≤ 3) {C : ℤ → Set (V × Geometry.Schreier.Vertex a)}
    (p : ∀ n, CutEdge v a (C n) → EdgePosition) (i : Bool)
    (nested : Antitone (fun n => cutGeodesicSide v a (p n) i))
    (vertexLast : ∀ x, ∃ last : ℤ, ∀ n, x ∈ cutVertexSide a (C n) i ↔ n ≤ last)
    (z : CosetCover v a) : ∃ last : ℤ, ∀ n, z ∈ cutGeodesicSide v a (p n) i ↔ n ≤ last := by
  obtain ⟨c, t, rfl⟩ := exists_cutChart_realization v a dim z
  let F := {x // c.HasVertex x}
  let _ : Finite F := c.finite_vertices.to_subtype
  have early : ∀ᶠ n in atBot, ∀ x : F, x.val ∈ cutVertexSide a (C n) i := by
    rw [Filter.eventually_all]
    intro x
    obtain ⟨last, hx⟩ := vertexLast x.val
    exact (eventually_le_atBot last).mono fun n hn => (hx n).mpr hn
  have late : ∀ᶠ n in atTop, ∀ x : F, x.val ∈ cutVertexSide a (C n) (!i) := by
    rw [Filter.eventually_all]
    intro x
    obtain ⟨last, hx⟩ := vertexLast x.val
    refine (eventually_gt_atTop last).mono fun n hn => ?_
    have outside : x.val ∉ cutVertexSide a (C n) i := fun inside => hn.not_ge ((hx n).mp inside)
    cases i <;> simpa only [cutVertexSide, Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_true,
      ite_false, Set.mem_compl_iff, not_not] using outside
  obtain ⟨n, fromEarly⟩ := early.exists
  obtain ⟨k, fromLate⟩ := late.exists
  apply mem_antitone_int_iff_le_last nested
  · exact ⟨n, c.realize_mem_side_of_all_vertices (p n) i t fun x hx => fromEarly ⟨x, hx⟩⟩
  · refine ⟨k, fun h => ?_⟩
    have opposite := c.realize_mem_side_of_all_vertices (p k) (!i) t fun x hx => fromLate ⟨x, hx⟩
    cases i
    · exact Set.disjoint_left.mp (disjoint_cutGeodesicSides v a (p k)) opposite h
    · exact Set.disjoint_left.mp (disjoint_cutGeodesicSides v a (p k)) h opposite

/-- The last-index property of a nested family of translated periodic
sides persists when the new sides are still nested. -/
theorem periodicCutSide_last_of_nested
    (dim : ∀ F ∈ K.faces, F.card ≤ 3) {p q : CutEdge v a S → EdgePosition}
    (move : ℤ → G) (i : Bool)
    (oldLast : ∀ z : CosetCover v 1, ∃ last : ℤ, ∀ n, z ∈ periodicCutSide p (move n) i ↔ n ≤ last)
    (nested : Antitone (fun n => periodicCutSide q (move n) i))
    (z : CosetCover v 1) : ∃ last : ℤ, ∀ n, z ∈ periodicCutSide q (move n) i ↔ n ≤ last := by
  let shore (n : ℤ) := translateVertex (move n) ⁻¹' regularCutSide v a S
  let E (n : ℤ) : CutEdge v 1 (shore n) ≃ RegularCutEdge v a S :=
    sheetCutEdgeEquiv v 1 (identityDeckSheet (move n)) (identityDeckSheet_action (move n))
  let q₀ (n : ℤ) := (q ∘ π) ∘ E n
  have side (r : CutEdge v a S → EdgePosition) (n : ℤ) :
      periodicCutSide r (move n) i = cutGeodesicSide v 1 ((r ∘ π) ∘ E n) i :=
    cutGeodesicSide_deckPullback (r ∘ π) (move n) dim i
  simp only [side] at nested ⊢
  apply cutGeodesicSides_last_of_vertex_thresholds dim q₀ i nested _ z
  intro x
  obtain ⟨last, hx⟩ := oldLast ((fiberAtVertex v 1 x.1 x.2).val)
  refine ⟨last, fun n => ?_⟩
  have here := hx n
  rw [side p n] at here
  exact (vertex_mem_cutGeodesicSide_iff v 1 ((p ∘ π) ∘ E n) i x).symm.trans here

/-- Along an affine perturbation, sufficiently small positive times
preserve all translated strict inclusions simultaneously and separate
all originally tied cut coordinates. -/
theorem eventually_affineCutPositions_preserve_deck_nesting
    (dim : ∀ F ∈ K.faces, F.card ≤ 3) (cut : FiniteCut (liftedGraph v a) S)
    (p : CutEdge v a S → EdgePosition) (velocity : CutEdge v a S → ℝ)
    (injective : Function.Injective velocity) :
    ∀ᶠ t in 𝓝[Set.Ioi (0 : ℝ)] 0,
      let q := affineCutPositions p velocity t
      Function.Injective (fun e => cutCoordinate v a e (q e)) ∧
      ∀ (g h : G) (i j : Bool), closure (periodicCutSide p g i) ⊆ periodicCutSide p h j →
        closure (periodicCutSide q g i) ⊆ periodicCutSide q h j := by
  filter_upwards [eventually_affineCutPositions_generic cut p velocity injective] with t ⟨generic, order, _⟩
  exact ⟨generic, periodicCutSide_nesting_of_preserved_order dim order⟩

end

end WellNestedWordProblem.AnnulusSplitting.Tracks

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.periodicCutSide_nesting_of_preserved_order
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.periodicCutSide_last_of_nested
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.eventually_affineCutPositions_preserve_deck_nesting
