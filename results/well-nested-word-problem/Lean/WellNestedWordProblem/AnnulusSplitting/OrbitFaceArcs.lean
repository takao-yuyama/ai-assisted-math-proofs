import WellNestedWordProblem.AnnulusSplitting.OrbitCutPositions
import WellNestedWordProblem.AnnulusSplitting.FaceClipLevels
import WellNestedWordProblem.AnnulusSplitting.ComplementContact

/-! Each nonempty piece of the alternating boundary in one face is
a genuine segment, and its interior joints are shared endpoints. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron

noncomputable section

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusOrbitFaceArcs {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G : Type} [Fintype V] [DecidableEq V] [Group G]
variable {K : AbstractSimplicialComplex V} {v : Voltage K G} {a : G}

local notation "Cover" => CosetCover v (1 : G)

/-- A nonempty clipped part of a track in one closed face, with the
original arc parameters and its joints with the neighboring pieces. -/
structure ClippedOrbitFaceArc (A : PositionedRegularCut v a) (g : G) (i : Bool) (n : ℤ) (f : CoverCell v 1 3) where
  start : simplex f.base.val
  finish : simplex f.base.val
  lo : unitInterval
  hi : unitInterval
  ordered : lo < hi
  injective_arc : Function.Injective (fun t : unitInterval => f.realization (by decide) (simplexPath start finish t))
  image_eq : clippedShoreBoundary (A.geometricSideOrbit g i) n ∩ range (f.realization (by decide)) =
    (fun t : unitInterval => f.realization (by decide) (simplexPath start finish t)) '' Icc lo hi
  interior_support : ∀ t : unitInterval, (t : ℝ) ∈ Ioo (0 : ℝ) 1 → ∀ z : V,
    0 < (f.realization (by decide) (simplexPath start finish t)).1.val z ↔ z ∈ f.base.val
  start_mark : ∃ e, f.realization (by decide) start = cutEdgePoint (A.orbitCutPositions g n) e ∧
    (cutEdgeCell v 1 _ e).Incidence f
  finish_mark : ∃ e, f.realization (by decide) finish = cutEdgePoint (A.orbitCutPositions g n) e ∧
    (cutEdgeCell v 1 _ e).Incidence f
  left_joint : lo = 0 ∨ ∃! j : ℤ, j ≠ n ∧
    f.realization (by decide) (simplexPath start finish lo) ∈ clippedShoreBoundary (A.geometricSideOrbit g i) j
  right_joint : hi = 1 ∨ ∃! j : ℤ, j ≠ n ∧
    f.realization (by decide) (simplexPath start finish hi) ∈ clippedShoreBoundary (A.geometricSideOrbit g i) j
  meet_at_endpoint : ∀ {j : ℤ} {t : unitInterval}, j ≠ n → t ∈ Icc lo hi →
    f.realization (by decide) (simplexPath start finish t) ∈ clippedShoreBoundary (A.geometricSideOrbit g i) j →
    t = lo ∨ t = hi

set_option maxHeartbeats 2000000 in
/-- In the generic arrangement every piece that meets a face can be
used as one nondegenerate edge in its polygonal segment graph. -/
theorem PositionedRegularCut.exists_clippedOrbitFaceArc (A : PositionedRegularCut v a) {g : G}
    {p : CutEdge v a A.shore → EdgePosition}
    (positions : A.positions = p ∘ projectRegularCutEdge v a)
    (distinct : Function.Injective (fun e => cutCoordinate v a e (p e)))
    (outside : ∀ k : ℤ, a ^ k ≠ g) (i : Bool) (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    (nested : ∀ n, closure (A.geometricSideOrbit g i (n + 2)) ⊆ A.geometricSideOrbit g i n)
    (last : ∀ x : Cover, ∃ e o : ℤ,
      (∀ n, x ∈ A.geometricSideOrbit g i (2 * n) ↔ n ≤ e) ∧
      (∀ n, x ∈ A.geometricSideOrbit g i (2 * n + 1) ↔ n ≤ o))
    (n : ℤ) (f : CoverCell v 1 3)
    (hit : (clippedShoreBoundary (A.geometricSideOrbit g i) n ∩ range (f.realization (by decide))).Nonempty) :
    Nonempty (ClippedOrbitFaceArc A g i n f) := by
  let S := A.geometricSideOrbit g i
  let pn := A.orbitCutPositions g n
  let T := cutNormalType v 1 (translateVertex (g ^ n)⁻¹ ⁻¹' regularCutSide v a A.shore)
  let P := projectivePositions (fun e => cutCoordinate v 1 e (pn e))
  have boundary (j : ℤ) : closure (S j) \ S j = cutGeodesicTrace v 1 (A.orbitCutPositions g j) :=
    A.closure_geometricSideOrbit_sdiff_eq_cutGeodesicTrace g i dim j
  obtain ⟨z, clipZ, u, atZ⟩ := hit
  have onZ : f.realization (by decide) u ∈ cutGeodesicTrace v 1 pn := atZ.symm ▸ ((boundary n) ▸ clipZ.1)
  rw [cutGeodesicTrace_eq_projective_trace, T.mem_trace_iff_faceGerm_hit P f u] at onZ
  obtain ⟨⟨h, face⟩, hZ⟩ := onZ
  subst f
  let f := h.face
  obtain ⟨x, y, realized⟩ := T.exists_realizeArc_eq_realization_simplexPath P h
  let arc := fun t : unitInterval => f.realization (by decide) (simplexPath x y t)
  have eqArc (t : unitInterval) : arc t = cutGermArc pn h t := realized t
  have onBoundary (t : unitInterval) : arc t ∈ closure (S n) \ S n := by
    rw [eqArc, boundary]
    exact cutGermArc_mem_cutGeodesicTrace pn h t
  have injective : Function.Injective arc := by
    intro s t equal
    exact T.realizeArc_injective P h ((eqArc s).symm.trans (equal.trans (eqArc t)))
  have markX : f.realization (by decide) x = cutEdgePoint pn h.vertex := by
    calc
      _ = arc 0 := congrArg (f.realization (by decide)) (Path.source (simplexPath x y)).symm
      _ = cutGermArc pn h 0 := eqArc 0
      _ = _ := (Path.source (T.realizeArc P h)).trans (geodesicVertex_eq_liftedEdgePoint v pn h.vertex)
  have markY : f.realization (by decide) y = cutEdgePoint pn (T.other h).vertex := by
    calc
      _ = arc 1 := congrArg (f.realization (by decide)) (Path.target (simplexPath x y)).symm
      _ = cutGermArc pn h 1 := eqArc 1
      _ = _ := (Path.target (T.realizeArc P h)).trans (geodesicVertex_eq_liftedEdgePoint v pn (T.other h).vertex)
  let q := A.orbitCutPositions g (n - 1)
  let r := A.orbitCutPositions g (n + 1)
  have avoidX : f.realization (by decide) x ∉ cutGeodesicTrace v 1 q ∪ cutGeodesicTrace v 1 r := by
    rw [markX]
    exact A.orbitCutPoint_avoid_adjacent_traces positions distinct outside n h.vertex
  have avoidY : f.realization (by decide) y ∉ cutGeodesicTrace v 1 q ∪ cutGeodesicTrace v 1 r := by
    rw [markY]
    exact A.orbitCutPoint_avoid_adjacent_traces positions distinct outside n (T.other h).vertex
  have underArc : arc ⁻¹' clippedShoreBoundary S n =
      arc ⁻¹' (closure (cutGeodesicSide v 1 q i) \ cutGeodesicSide v 1 r i) := by
    ext t
    change (arc t ∈ closure (S n) \ S n ∧
      arc t ∈ closure (A.geometricSideOrbit g i (n - 1)) \ A.geometricSideOrbit g i (n + 1)) ↔
        arc t ∈ closure (cutGeodesicSide v 1 q i) \ cutGeodesicSide v 1 r i
    rw [A.geometricSideOrbit_eq_geodesicSide g i (n - 1) dim,
      A.geometricSideOrbit_eq_geodesicSide g i (n + 1) dim]
    exact and_iff_right (onBoundary t)
  have nonempty : (arc ⁻¹' clippedShoreBoundary S n).Nonempty := by
    obtain ⟨t, atT⟩ := hZ
    have point : arc t = z := (eqArc t).trans (atT.trans atZ)
    exact ⟨t, show arc t ∈ clippedShoreBoundary S n by rw [point]; exact clipZ⟩
  have disjoint := A.disjoint_adjacent_orbitCutTraces g i dim nested n
  rcases faceArc_preimage_closed_sides_nontrivial_interval f x y q r dim i i avoidX avoidY disjoint with
    empty | ⟨lo, hi, ordered, eq, meets⟩
  · exact (nonempty.ne_empty (underArc.trans empty)).elim
  have interval : arc ⁻¹' clippedShoreBoundary S n = Icc lo hi := underArc.trans eq
  have image : clippedShoreBoundary S n ∩ range (f.realization (by decide)) = arc '' Icc lo hi := by
    ext w
    constructor
    · rintro ⟨inside, d, rfl⟩
      have on : f.realization (by decide) d ∈ cutGeodesicTrace v 1 pn := (boundary n) ▸ inside.1
      have zero := (cutFaceLevel_eq_zero_iff v 1 pn f d).mpr on
      obtain ⟨t, ht⟩ := (cutFaceLevel_eq_zero_iff_mem_germ v 1 pn (⟨h, rfl⟩ : T.faceGerms f) d).mp zero
      have equal : arc t = f.realization (by decide) d := (eqArc t).trans ht
      have here : arc t ∈ clippedShoreBoundary S n := equal.symm ▸ inside
      have pre : t ∈ arc ⁻¹' clippedShoreBoundary S n := here
      exact ⟨t, interval ▸ pre, equal⟩
    · rintro ⟨t, ht, rfl⟩
      have pre : t ∈ arc ⁻¹' clippedShoreBoundary S n := interval.symm ▸ ht
      exact ⟨pre, ⟨simplexPath x y t, rfl⟩⟩
  have continuousArc : Continuous arc := (f.realization (by decide)).continuous.comp (simplexPath x y).continuous
  have endpoints := clippedShoreBoundary_parameter_endpoints S
    (A.isOpen_geometricSideOrbit g i dim) continuousArc onBoundary ordered.le interval
  have joint (t : unitInterval) (ht : t ∈ Icc lo hi)
      (near : arc t ∈ (closure (S (n - 1)) \ S (n - 1)) ∪ (closure (S (n + 1)) \ S (n + 1))) :
      ∃! j : ℤ, j ≠ n ∧ arc t ∈ clippedShoreBoundary S j := by
    have pre : t ∈ arc ⁻¹' clippedShoreBoundary S n := interval.symm ▸ ht
    exact clippedShoreBoundary_existsUnique_neighbor S nested last pre near
  have support (t : unitInterval) (inside : (t : ℝ) ∈ Ioo (0 : ℝ) 1) (w : V) :
      0 < (arc t).1.val w ↔ w ∈ f.base.val := by
    rw [eqArc]
    exact T.realizeArc_support P h t inside w
  refine ⟨⟨x, y, lo, hi, ordered, injective, image, support,
    ⟨_, markX, h.property⟩, ⟨_, markY, T.other_incidence h⟩,
    endpoints.1.imp id (joint lo ⟨le_rfl, ordered.le⟩),
    endpoints.2.imp id (joint hi ⟨ordered.le, le_rfl⟩), ?_⟩⟩
  intro j t different ht other
  have own : t ∈ arc ⁻¹' clippedShoreBoundary S n := interval.symm ▸ ht
  have close := index_separation_of_mem_clippedShoreBoundaries S nested last own other
  have only : j = n - 1 ∨ j = n + 1 := by omega
  have onOther := other.1
  rw [boundary] at onOther
  have onEdge : arc t ∈ cutGeodesicTrace v 1 q ∪ cutGeodesicTrace v 1 r := by
    rcases only with rfl | rfl
    · exact Or.inl onOther
    · exact Or.inr onOther
  exact meets t (eq.symm ▸ ht) onEdge

/-- The clipped-face construction for the original locally shortest axis. -/
theorem LocallyShortestAxis.exists_clippedOrbitFaceArc (A : LocallyShortestAxis v a) {g : G}
    {p : CutEdge v a A.shore → EdgePosition}
    (positions : A.positions = p ∘ projectRegularCutEdge v a)
    (distinct : Function.Injective (fun e => cutCoordinate v a e (p e)))
    (outside : ∀ k : ℤ, a ^ k ≠ g) (i : Bool) (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    (nested : ∀ n, closure (A.geometricSideOrbit g i (n + 2)) ⊆ A.geometricSideOrbit g i n)
    (last : ∀ x : Cover, ∃ e o : ℤ,
      (∀ n, x ∈ A.geometricSideOrbit g i (2 * n) ↔ n ≤ e) ∧
      (∀ n, x ∈ A.geometricSideOrbit g i (2 * n + 1) ↔ n ≤ o))
    (n : ℤ) (f : CoverCell v 1 3)
    (hit : (clippedShoreBoundary (A.geometricSideOrbit g i) n ∩ range (f.realization (by decide))).Nonempty) :
    Nonempty (ClippedOrbitFaceArc A.positioned g i n f) :=
  A.positioned.exists_clippedOrbitFaceArc positions distinct outside i dim nested last n f hit

namespace ClippedOrbitFaceArc

variable {A : PositionedRegularCut v a} {g : G} {i : Bool} {n : ℤ} {f : CoverCell v 1 3}
variable (B : ClippedOrbitFaceArc A g i n f)

local notation "S" => A.geometricSideOrbit g i
local notation "clip" => clippedShoreBoundary S

abbrev point (t : unitInterval) : Cover :=
  f.realization (by decide) (simplexPath B.start B.finish t)

abbrev endpoint (finish : Bool) : Cover :=
  B.point (if finish then B.hi else B.lo)

/-- A terminal is an endpoint lying at the end of the original arc. -/
def IsTerminal (finish : Bool) : Prop :=
  if finish then B.hi = 1 else B.lo = 0

theorem endpoint_ne : B.endpoint false ≠ B.endpoint true :=
  fun eq => B.ordered.ne (B.injective_arc eq)

theorem endpoint_in_clip_face (finish : Bool) : B.endpoint finish ∈ clip n ∩ range (f.realization (by decide)) := by
  rw [B.image_eq]
  cases finish
  · exact ⟨B.lo, ⟨le_rfl, B.ordered.le⟩, rfl⟩
  · exact ⟨B.hi, ⟨B.ordered.le, le_rfl⟩, rfl⟩

theorem exists_mark_of_terminal {finish : Bool} (terminal : B.IsTerminal finish) :
    ∃ e, B.endpoint finish = cutEdgePoint (A.orbitCutPositions g n) e ∧
      (cutEdgeCell v 1 _ e).Incidence f := by
  cases finish
  · change B.lo = 0 at terminal
    obtain ⟨e, eq, inc⟩ := B.start_mark
    refine ⟨e, ?_, inc⟩
    change B.point B.lo = cutEdgePoint (A.orbitCutPositions g n) e
    rw [terminal]
    exact (congrArg (f.realization (by decide)) (Path.source (simplexPath B.start B.finish))).trans eq
  · change B.hi = 1 at terminal
    obtain ⟨e, eq, inc⟩ := B.finish_mark
    refine ⟨e, ?_, inc⟩
    change B.point B.hi = cutEdgePoint (A.orbitCutPositions g n) e
    rw [terminal]
    exact (congrArg (f.realization (by decide)) (Path.target (simplexPath B.start B.finish))).trans eq

theorem existsUnique_neighbor_of_not_terminal {finish : Bool} (interior : ¬ B.IsTerminal finish) :
    ∃! j : ℤ, j ≠ n ∧ B.endpoint finish ∈ clip j := by
  cases finish
  · exact B.left_joint.resolve_left interior
  · exact B.right_joint.resolve_left interior

theorem exists_endpoint_of_shared_point {j : ℤ} (other : j ≠ n)
    {z : Cover} (own : z ∈ clip n ∩ range (f.realization (by decide))) (near : z ∈ clip j) :
    ∃ finish : Bool, B.endpoint finish = z := by
  rw [B.image_eq] at own
  obtain ⟨t, ht, rfl⟩ := own
  rcases B.meet_at_endpoint other ht near with eq | eq
  · exact ⟨false, congrArg B.point eq.symm⟩
  · exact ⟨true, congrArg B.point eq.symm⟩

theorem terminal_avoids_other_piece
    {p : CutEdge v a A.shore → EdgePosition}
    (positions : A.positions = p ∘ projectRegularCutEdge v a)
    (distinct : Function.Injective (fun e => cutCoordinate v a e (p e)))
    (outside : ∀ k : ℤ, a ^ k ≠ g) (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    (nested : ∀ m, closure (S (m + 2)) ⊆ S m)
    (last : ∀ x : Cover, ∃ e o : ℤ,
      (∀ m, x ∈ S (2 * m) ↔ m ≤ e) ∧ (∀ m, x ∈ S (2 * m + 1) ↔ m ≤ o))
    {finish : Bool} (terminal : B.IsTerminal finish) {j : ℤ} (other : j ≠ n) :
    B.endpoint finish ∉ clip j := by
  intro hit
  have close := index_separation_of_mem_clippedShoreBoundaries S nested last
    (B.endpoint_in_clip_face finish).1 hit
  have neighbor : j = n - 1 ∨ j = n + 1 := by omega
  obtain ⟨e, eq, _⟩ := B.exists_mark_of_terminal terminal
  apply A.orbitCutPoint_avoid_adjacent_traces positions distinct outside n e
  rw [← eq]
  have onTrace := hit.1
  rw [A.closure_geometricSideOrbit_sdiff_eq_cutGeodesicTrace g i dim] at onTrace
  rcases neighbor with rfl | rfl
  · exact Or.inl onTrace
  · exact Or.inr onTrace

include B in
/-- Distinct pieces in the same face share at most one point. In
particular they cannot give parallel edges of the endpoint graph. -/
theorem shared_points_subsingleton
    {p : CutEdge v a A.shore → EdgePosition}
    (positions : A.positions = p ∘ projectRegularCutEdge v a)
    (distinct : Function.Injective (fun e => cutCoordinate v a e (p e)))
    (outside : ∀ k : ℤ, a ^ k ≠ g) (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    (nested : ∀ m, closure (S (m + 2)) ⊆ S m)
    (last : ∀ x : Cover, ∃ e o : ℤ,
      (∀ m, x ∈ S (2 * m) ↔ m ≤ e) ∧ (∀ m, x ∈ S (2 * m + 1) ↔ m ≤ o))
    {j : ℤ} (other : j ≠ n) :
    ((clip n ∩ range (f.realization (by decide))) ∩ clip j).Subsingleton := by
  intro x hx y hy
  have close := index_separation_of_mem_clippedShoreBoundaries S nested last hx.1.1 hx.2
  have neighbor : j = n - 1 ∨ j = n + 1 := by omega
  obtain ⟨e, eq, _⟩ := B.start_mark
  have avoid : f.realization (by decide) B.start ∉ cutGeodesicTrace v 1 (A.orbitCutPositions g j) := by
    rw [eq]
    intro hit
    apply A.orbitCutPoint_avoid_adjacent_traces positions distinct outside n e
    rcases neighbor with rfl | rfl
    · exact Or.inl hit
    · exact Or.inr hit
  have one := faceArc_preimage_trace_subsingleton_of_start_avoid f B.start B.finish
    (A.orbitCutPositions g j) avoid
  have onTrace {z : Cover} (hit : z ∈ clip j) : z ∈ cutGeodesicTrace v 1 (A.orbitCutPositions g j) := by
    rw [← A.closure_geometricSideOrbit_sdiff_eq_cutGeodesicTrace g i dim]
    exact hit.1
  have xOn : x ∈ B.point '' Icc B.lo B.hi := B.image_eq ▸ hx.1
  have yOn : y ∈ B.point '' Icc B.lo B.hi := B.image_eq ▸ hy.1
  obtain ⟨s, _, rfl⟩ := xOn
  obtain ⟨t, _, rfl⟩ := yOn
  exact congrArg B.point (one (onTrace hx.2) (onTrace hy.2))

/-- A point of a clipped segment on a lifted edge is a terminal of
that segment. The interior parameters have all three active labels. -/
theorem exists_terminal_of_mem_lifted_edge {z : Cover}
    (piece : z ∈ clip n ∩ range (f.realization (by decide)))
    {edge : CoverCell v 1 2} (atEdge : z ∈ range (edge.realization (by decide))) :
    ∃ finish : Bool, B.IsTerminal finish ∧ B.endpoint finish = z := by
  rw [B.image_eq] at piece
  obtain ⟨t, ht, rfl⟩ := piece
  by_cases start : t = 0
  · have eq : B.lo = 0 := le_antisymm (start ▸ ht.1) B.lo.property.1
    exact ⟨false, eq, congrArg B.point (eq.trans start.symm)⟩
  · by_cases finish : t = 1
    · have eq : B.hi = 1 := le_antisymm B.hi.property.2 (finish ▸ ht.2)
      exact ⟨true, eq, congrArg B.point (eq.trans finish.symm)⟩
    · obtain ⟨q, hq⟩ := atEdge
      have inside : (t : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne t.property.1 (fun e => start (Subtype.ext e.symm)),
        lt_of_le_of_ne t.property.2 (fun e => finish (Subtype.ext e))⟩
      have subset : f.base.val ⊆ edge.base.val := by
        intro z hz
        have positive := (B.interior_support t inside z).mpr hz
        have coordinate : (edge.realization (by decide) q).1.val z = (B.point t).1.val z :=
          congrArg (fun w : Cover => w.1.val z) hq
        have edgePositive : 0 < (edge.realization (by decide) q).1.val z := coordinate.symm ▸ positive
        by_contra absent
        exact (ne_of_gt edgePositive) (q.property.2.2 z absent)
      have impossible := Finset.card_le_card subset
      rw [f.base.property.2, edge.base.property.2] at impossible
      omega

end ClippedOrbitFaceArc

end

end WellNestedWordProblem.AnnulusSplitting.Tracks
