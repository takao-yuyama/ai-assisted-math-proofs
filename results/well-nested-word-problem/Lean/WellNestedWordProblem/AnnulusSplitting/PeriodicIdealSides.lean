import WellNestedWordProblem.AnnulusSplitting.ShiftedCrossing
import WellNestedWordProblem.AnnulusSplitting.PowerDeckCuts

/-! Cut sides that differ by finitely many vertices downstairs
have the same ideal boundary upstairs. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.RayBoundary WellNestedWordProblem.Geometry.Quasiconvex

noncomputable section

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusPeriodicIdealSides {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G T : Type} [Fintype V] [DecidableEq V] [Group G] {ev : T → G}
variable {K : AbstractSimplicialComplex V} {v : Voltage K G} {m : Marking ev}

local notation "D" => liftedGraph v (1 : G)
local notation "O" => Geometry.wordDistance m
local notation "Vertex" => (V × Geometry.Schreier.Vertex (1 : G))

omit [Fintype V] in
/-- Labels of vertices projecting to a finite subset of a cyclic
cover are at uniformly bounded distance from the cyclic subgroup. -/
private theorem finite_projection_near_powers (a : G) {F : Set (V × Geometry.Schreier.Vertex a)} (finite : F.Finite) :
    ∃ B : ℕ, ∀ x : Vertex, identityGraphToCoset v a x ∈ F →
      ∃ j : ℤ, (O).d x.2.out (a ^ j) ≤ B := by
  classical
  let lift (y : V × Geometry.Schreier.Vertex a) : Vertex := (identityGraphToCoset_surjective v a y).choose
  let length (y : V × Geometry.Schreier.Vertex a) := (O).d 1 (lift y).2.out
  refine ⟨finite.toFinset.sup length, fun x hx => ?_⟩
  let y := identityGraphToCoset v a x
  have projects : identityGraphToCoset v a (lift y) = identityGraphToCoset v a x :=
    (identityGraphToCoset_surjective v a y).choose_spec
  obtain ⟨j, eq⟩ := same_fiber_translate projects
  have rel : (O).d (a ^ j * 1) (a ^ j * (lift y).2.out) = length y :=
    MullerSchupp.CenterGeometry.dist_translate m.norm (a ^ j) 1 (lift y).2.out
  rw [mul_one] at rel
  refine ⟨j, ?_⟩
  calc
    (O).d x.2.out (a ^ j) = (O).d (a ^ j) (a ^ j * (lift y).2.out) := by
      rw [(O).symm, eq, translated_vertex_out]
    _ = length y := rel
    _ ≤ finite.toFinset.sup length := Finset.le_sup (finite.mem_toFinset.mpr hx)

namespace LocallyShortestAxis

variable {a : G}

private theorem idealSide_subset_of_finiteDifference (A B : LocallyShortestAxis v a) (P : AxisPoles m a)
    (ambient : (D).Preconnected) (dim : ∀ F ∈ K.faces, F.card ≤ 3) (δ : ℕ)
    (hyp : Geometry.Rips.FourPoint (Geometry.wordDistance m) δ) (s t : Bool)
    (diff : FiniteDifference (cutVertexSide a A.shore s) (cutVertexSide a B.shore t)) :
    A.idealSide m s ⊆ B.idealSide m t := by
  intro x inA
  by_cases polar : x ∈ P.points
  · exact B.poles_subset_idealSide P ambient dim δ hyp t polar
  by_contra missed
  have inB : x ∈ B.idealSide m (!t) :=
    ((B.idealSide_properties P ambient dim δ hyp t).2.1.symm ▸ mem_univ x :
      x ∈ B.idealSide m t ∪ B.idealSide m (!t)).resolve_left missed
  obtain ⟨Q, convex⟩ := P.exists_quasiconvex δ hyp
  have tracksA := (mem_regionIdealBoundary_regular_side_iff v m a A.positions ambient dim δ Q hyp convex
    A.finiteCut A.edge s x).mp inA
  have tracksB := (mem_regionIdealBoundary_regular_side_iff v m a B.positions ambient dim δ Q hyp convex
    B.finiteCut B.edge (!t) x).mp inB
  have outside : ¬ NearRegularTrace v a B.positions m x := by
    rw [nearRegularTrace_iff_mem_cyclicLimitSet v a B.positions m B.finiteCut B.edge x, P.limit_eq δ hyp]
    exact polar
  obtain ⟨R, witnesses⟩ := (nearTraceRegion_side_iff_vertex_labels v m A.positions dim s x).mp tracksA
  obtain ⟨N, liesB⟩ := eventually_vertices_on_side_near_ray v m a B.positions ambient dim δ Q R hyp
    convex B.finiteCut B.edge (!t) x outside tracksB
  let F := {z | ¬ (z ∈ cutVertexSide a A.shore s ↔ z ∈ cutVertexSide a B.shore t)}
  obtain ⟨L, nearPeriod⟩ := finite_projection_near_powers (v := v) (m := m) a (show F.Finite from diff)
  apply polar
  rw [← P.limit_eq δ hyp]
  let H := (letI := Geometry.Electric.Combing.toGroup G; Subgroup.zpowers a)
  refine ⟨2 * δ + Q, uniform_limit_tracking m δ hyp H Q convex x (R + L) (fun n => ?_)⟩
  let k := max n N
  obtain ⟨y, hy, near⟩ := witnesses k
  have inside : identityGraphToCoset v a y ∈ cutVertexSide a A.shore s := by cases s <;> exact hy
  have hB := liesB k (le_max_right _ _) y near
  have outsideB : identityGraphToCoset v a y ∉ cutVertexSide a B.shore t := by
    cases t
    · exact fun h => h hB
    · exact hB
  obtain ⟨j, close⟩ := nearPeriod y (fun same => outsideB (same.mp inside))
  exact ⟨k, le_max_left _ _, a ^ j, (mem_zpowers_iff_project a _).mpr ⟨j, rfl⟩,
    ((O).triangle _ _ _).trans (Nat.add_le_add near close)⟩

/-- Moving a cut side by a finite difference in the cyclic cover
preserves its ideal boundary in the regular cover. -/
theorem idealSide_eq_of_finiteDifference (A B : LocallyShortestAxis v a) (P : AxisPoles m a)
    (ambient : (D).Preconnected) (dim : ∀ F ∈ K.faces, F.card ≤ 3) (δ : ℕ)
    (hyp : Geometry.Rips.FourPoint (Geometry.wordDistance m) δ) (s t : Bool)
    (diff : FiniteDifference (cutVertexSide a A.shore s) (cutVertexSide a B.shore t)) :
    A.idealSide m s = B.idealSide m t :=
  Set.Subset.antisymm (A.idealSide_subset_of_finiteDifference B P ambient dim δ hyp s t diff)
    (B.idealSide_subset_of_finiteDifference A P ambient dim δ hyp t s diff.symm)

/-- Pull back the axis through the generator's deck permutation in
the power cover, keeping the exact downstairs shore. -/
theorem exists_powerDeck_pullback {g : G} {power : ℕ} (A : LocallyShortestAxis v (g ^ power))
    (dim : ∀ F ∈ K.faces, F.card ≤ 3) (δ : ℕ) (hyp : Geometry.Rips.FourPoint (Geometry.wordDistance m) δ) :
    ∃ B : LocallyShortestAxis v (g ^ power),
      B.shore = powerDeckVertex (V := V) g power ⁻¹' A.shore ∧
      ∀ i : Bool, boundaryAction m δ hyp g '' B.idealSide m i = A.idealSide m i := by
  let a := g ^ power
  let σ := Geometry.Schreier.powerDeck g a power rfl
  let T := powerDeckVertex (V := V) g power ⁻¹' A.shore
  have equivariant (k : G) (x : Geometry.Schreier.Vertex a) :
      σ (Voltage.rightAct k x) = Voltage.rightAct k (σ x) :=
    Geometry.Schreier.powerDeck_rightTranslate rfl k x
  have cut : FiniteCut (liftedGraph v a) T :=
    finiteCut_sheetEquivPreimage v σ equivariant A.finiteCut
  have colours : regularCutSide v a T = translateVertex g ⁻¹' regularCutSide v a A.shore := by
    ext x
    obtain ⟨u, y⟩ := x
    induction y using Quotient.inductionOn
    rfl
  obtain ⟨p, ⟨e⟩, connected, minimal, _, moved⟩ :=
    exists_locallyShortest_regularCut_deckPullback_of_shore v m δ hyp dim a g A.edge A.positions
      A.connected A.minimum colours
  exact ⟨⟨T, cut, e, p, connected, minimal⟩, rfl, moved⟩

/-- With at most two ends in the cover of a positive power, the
generator permutes the two signed ideal sides of each shortest axis
in that cover. -/
theorem idealSides_translate_fix_or_swap_of_at_most_two_ends {g : G} {power : ℕ}
    (A : LocallyShortestAxis v (g ^ power)) (H : AxisPoles m g) (positive : power ≠ 0)
    (ambient : (D).Preconnected) (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    (δ : ℕ) (hyp : Geometry.Rips.FourPoint (Geometry.wordDistance m) δ)
    (connected : (liftedGraph v (g ^ power)).Preconnected)
    (noThree : ¬ ∃ f : Fin 3 → (liftedGraph v (g ^ power)).end, Function.Injective f) :
    (∀ i : Bool, boundaryAction m δ hyp g '' A.idealSide m i = A.idealSide m i) ∨
      (∀ i : Bool, boundaryAction m δ hyp g '' A.idealSide m i = A.idealSide m (!i)) := by
  let a := g ^ power
  let P := H.positivePower positive
  let _ := graphLocallyFinite v a
  obtain ⟨B, _, moved⟩ := A.exists_powerDeck_pullback dim δ hyp
  rcases B.finiteCut.same_or_complement connected noThree A.finiteCut with same | other
  · refine Or.inl (fun i => ?_)
    have diff : FiniteDifference (cutVertexSide a B.shore i) (cutVertexSide a A.shore i) := by
      cases i
      · exact same.compl
      · exact same
    have movedSide := moved i
    rw [B.idealSide_eq_of_finiteDifference A P ambient dim δ hyp i i diff] at movedSide
    exact movedSide
  · refine Or.inr (fun i => ?_)
    have diff : FiniteDifference (cutVertexSide a B.shore (!i)) (cutVertexSide a A.shore i) := by
      cases i
      · exact other
      · change FiniteDifference B.shoreᶜ A.shore
        simpa only [compl_compl] using other.compl
    have movedSide := moved (!i)
    rw [B.idealSide_eq_of_finiteDifference A P ambient dim δ hyp (!i) i diff] at movedSide
    exact movedSide

/-- If the generator preserves the ideal sides of a shortest axis in
the cover of a positive power, the cyclic quotient by the generator
has two ends. A point outside the pole pair distinguishes the sides. -/
theorem nontrivial_end_of_preserved_ideal_sides {g : G} {power : ℕ}
    (A : LocallyShortestAxis v (g ^ power)) (H : AxisPoles m g) (positive : 0 < power)
    (ambient : (D).Preconnected) (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    (δ : ℕ) (hyp : Geometry.Rips.FourPoint (Geometry.wordDistance m) δ)
    (connected : (liftedGraph v (g ^ power)).Preconnected) (connectedLower : (liftedGraph v g).Preconnected)
    (noThree : ¬ ∃ f : Fin 3 → (liftedGraph v (g ^ power)).end, Function.Injective f)
    {x : Boundary (Geometry.wordDistance m) (1 : G)} (off : x ∉ H.points)
    (preserves : ∀ i : Bool, boundaryAction m δ hyp g '' A.idealSide m i = A.idealSide m i) :
    Nontrivial (liftedGraph v g).end := by
  let P := H.positivePower positive.ne'
  let _ := graphLocallyFinite v (g ^ power)
  let _ := graphLocallyFinite v g
  obtain ⟨B, shore, moved⟩ := A.exists_powerDeck_pullback dim δ hyp
  have diff : FiniteDifference A.shore (powerDeckVertex (V := V) g power ⁻¹' A.shore) := by
    rw [← shore]
    rcases B.finiteCut.same_or_complement connected noThree A.finiteCut with same | other
    · exact same.symm
    · have sideEq := B.idealSide_eq_of_finiteDifference A P ambient dim δ hyp true false other
      have movedSide := moved true
      rw [sideEq, preserves false] at movedSide
      have cover : x ∈ A.idealSide m true ∪ A.idealSide m false :=
        (A.idealSide_properties P ambient dim δ hyp true).2.1.symm ▸ mem_univ _
      have both : x ∈ A.idealSide m true ∩ A.idealSide m false :=
        cover.elim (fun hit => ⟨hit, movedSide.symm ▸ hit⟩) (fun hit => ⟨movedSide ▸ hit, hit⟩)
      exact (off ((A.idealSide_properties P ambient dim δ hyp true).2.2 ▸ both)).elim
  exact (WellNestedWordProblem.GraphEnds.nontrivial_end_iff_deck_preserves_cut connected connectedLower noThree A.finiteCut
    (powerGraphToCoset v g power) (powerDeckVertex g power) power (powerGraphToCoset_surjective v g power)
    (fun _ finite => finite_preimage_powerGraphToCoset v g positive finite)
    (fun edge => Or.inr ((powerGraphToCoset v g power).map_adj edge))
    (fun edge => powerGraphToCoset_lift v g power edge) (powerDeckVertex_projects v g power)
    (powerDeckVertex_fiber_orbit v g power positive)).mpr diff

end LocallyShortestAxis

end

end WellNestedWordProblem.AnnulusSplitting.Tracks

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.LocallyShortestAxis.idealSide_eq_of_finiteDifference
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.LocallyShortestAxis.idealSides_translate_fix_or_swap_of_at_most_two_ends
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.LocallyShortestAxis.nontrivial_end_of_preserved_ideal_sides
