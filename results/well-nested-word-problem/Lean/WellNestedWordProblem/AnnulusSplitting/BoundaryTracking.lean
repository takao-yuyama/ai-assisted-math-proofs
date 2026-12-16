import WellNestedWordProblem.AnnulusSplitting.LabelMetric
import WellNestedWordProblem.AnnulusSplitting.TraceTailPoles
import WellNestedWordProblem.AnnulusSplitting.TraceLimitSeparation

/-! Away from the cyclic limit set, the colour of lifted vertices in any
fixed word neighbourhood of a boundary ray is eventually constant. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set SimpleGraph WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.RayBoundary WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.TriangleCore

noncomputable section

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusBoundaryTracking {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G T : Type} [Fintype V] [DecidableEq V] [Group G] {ev : T → G}
variable {K : AbstractSimplicialComplex V} (v : Voltage K G) (m : Marking ev)

local notation "Vertex" => (V × Geometry.Schreier.Vertex (1 : G))
local notation "D" => liftedGraph v (1 : G)
local notation "O" => Geometry.wordDistance m
local notation "BoundaryAtOne" => Boundary (Geometry.wordDistance m) (1 : G)

private abbrev pointOfVertex (x : Vertex) : CosetCover v (1 : G) := (fiberAtVertex v 1 x.1 x.2).val

theorem vertex_active_at_own_point (z : Vertex) :
    activeVertex v 1 (fiberAtVertex v 1 z.1 z.2).val z := by
  apply (CutChart.vertex z).active_of_hasVertex () rfl
  change 0 < (vertex K z.1).val z.1
  simp [vertex]

/-- An active label at a point of a side is uniformly close to the label
of a vertex of that side, including within intersected triangles. -/
theorem exists_same_side_vertex_near_active_label {S : Set Vertex} (p : CutEdge v 1 S → EdgePosition)
    (dim : ∀ F ∈ K.faces, F.card ≤ 3) (i : Bool) :
    ∃ L : ℕ, ∀ {z u}, z ∈ cutGeodesicSide v 1 p i → activeVertex v 1 z u →
      ∃ y ∈ cutVertexSide 1 S i, (O).d u.2.out y.2.out ≤ L := by
  obtain ⟨L, step⟩ := exists_adjacent_label_bound v m
  refine ⟨L, fun {z u} hz active => ?_⟩
  obtain ⟨c, t, rfl⟩ := exists_cutChart_realization v 1 dim z
  have side := (realize_mem_cutGeodesicSide_iff v 1 p i c t).mp hz
  obtain ⟨y, inChart, inSide⟩ := CutChart.exists_vertex_of_onCutSide v 1 p i c t side
  refine ⟨y, inSide, ?_⟩
  by_cases same : u = y
  · rw [same, (O).refl]
    exact Nat.zero_le _
  · exact step (CutChart.adj_of_hasVertices v 1 (CutChart.hasVertex_of_active active) inChart same)

/-- Near a geodesic side one can use lifted vertices belonging to that
side as the witnesses for bounded tracking. -/
theorem nearTraceRegion_side_iff_vertex_labels {S : Set Vertex} (p : CutEdge v 1 S → EdgePosition)
    (dim : ∀ F ∈ K.faces, F.card ≤ 3) (i : Bool) (x : BoundaryAtOne) :
    NearTraceRegion v m (cutGeodesicSide v 1 p i) x ↔
      ∃ R : ℕ, ∀ n : ℕ, ∃ y ∈ cutVertexSide 1 S i, (O).d ((repr x).pt n) y.2.out ≤ R := by
  constructor
  · rintro ⟨R, goesNear⟩
    obtain ⟨L, approximate⟩ := exists_same_side_vertex_near_active_label v m p dim i
    refine ⟨R + L, fun n => ?_⟩
    obtain ⟨z, hz, u, active, dist⟩ := goesNear n
    obtain ⟨y, inSide, close⟩ := approximate hz active
    exact ⟨y, inSide, ((O).triangle _ u.2.out _).trans (Nat.add_le_add dist close)⟩
  · rintro ⟨R, goesNear⟩
    refine ⟨R, fun n => ?_⟩
    obtain ⟨y, hy, close⟩ := goesNear n
    exact ⟨pointOfVertex v y, (vertex_mem_cutGeodesicSide_iff v 1 p i y).mpr hy, y,
      vertex_active_at_own_point v y, close⟩

variable (a : G) {S : Set (V × Geometry.Schreier.Vertex a)} (p : RegularCutEdge v a S → EdgePosition)

local notation "RegularFrontier" => frontier D (regularCutSide v a S)

private theorem exists_frontier_label_near (ambient : (D).Preconnected) (R : ℕ) :
    ∃ L : ℕ, ∀ (i : Bool) {y z : Vertex}, y ∈ cutVertexSide 1 (regularCutSide v a S) i →
      z ∉ cutVertexSide 1 (regularCutSide v a S) i → (O).d y.2.out z.2.out ≤ R →
      ∃ w ∈ RegularFrontier, (O).d y.2.out w.2.out ≤ L := by
  obtain ⟨L, walks⟩ := exists_bounded_label_walk v m ambient R
  refine ⟨L, fun i {y z} inside outside nearby => ?_⟩
  obtain ⟨w, hw⟩ := walks nearby
  obtain ⟨d, hd, onSide, offSide⟩ := w.exists_boundary_dart (cutVertexSide 1 (regularCutSide v a S) i) inside outside
  have onFrontier : d.fst ∈ RegularFrontier := by
    refine ⟨d.snd, d.adj, fun same => offSide (?_ : d.snd ∈ cutVertexSide 1 (regularCutSide v a S) i)⟩
    cases i
    · exact (not_congr same).mp onSide
    · exact same.mp onSide
  exact ⟨d.fst, onFrontier, hw _ (w.dart_fst_mem_support_of_mem_darts hd)⟩

/-- A ray outside the cyclic limit set eventually leaves every fixed
word neighbourhood of the frontier of the lifted cut. -/
theorem eventually_far_from_regular_frontier (δ Q R : ℕ) (hyp : Geometry.Rips.FourPoint (Geometry.wordDistance m) δ)
    (convex : IsQuasiconvex m (letI := Geometry.Electric.Combing.toGroup G; Subgroup.zpowers a) Q)
    (cut : FiniteCut (liftedGraph v a) S) (e : RegularCutEdge v a S)
    (x : BoundaryAtOne) (outside : ¬ NearRegularTrace v a p m x) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ y ∈ RegularFrontier, R < (O).d ((repr x).pt n) y.2.out := by
  let H := (letI := Geometry.Electric.Combing.toGroup G; Subgroup.zpowers a)
  obtain ⟨B, nearPower, _⟩ := active_vertices_regular_trace_near_powers v a m cut e p
  by_contra! visits
  apply outside
  apply (nearRegularTrace_iff_mem_cyclicLimitSet v a p m cut e x).mpr
  refine ⟨2 * δ + Q, uniform_limit_tracking m δ hyp H Q convex x (R + B) (fun n => ?_)⟩
  obtain ⟨j, hj, y, frontierPoint, near⟩ := visits n
  obtain ⟨z, onTrace, active⟩ := (mem_frontier_iff_active_on_cutGeodesicTrace v 1 p y).mp frontierPoint
  obtain ⟨k, close⟩ := nearPower z onTrace y active
  refine ⟨j, hj, a ^ k, (mem_zpowers_iff_project a _).mpr ⟨k, rfl⟩, ?_⟩
  exact ((O).triangle _ y.2.out _).trans (Nat.add_le_add near ((O).symm _ _ |>.trans_le close))

/-- If a ray follows one side and stays away from the cyclic limit set,
all sufficiently late bounded-near vertices lie on that same side. -/
theorem eventually_vertices_on_side_near_ray (ambient : (D).Preconnected)
    (dim : ∀ F ∈ K.faces, F.card ≤ 3) (δ Q R : ℕ) (hyp : Geometry.Rips.FourPoint (Geometry.wordDistance m) δ)
    (convex : IsQuasiconvex m (letI := Geometry.Electric.Combing.toGroup G; Subgroup.zpowers a) Q)
    (cut : FiniteCut (liftedGraph v a) S) (e : RegularCutEdge v a S)
    (i : Bool) (x : BoundaryAtOne) (outside : ¬ NearRegularTrace v a p m x)
    (tracks : NearTraceRegion v m (cutGeodesicSide v 1 p i) x) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ z : Vertex, (O).d ((repr x).pt n) z.2.out ≤ R → z ∈ cutVertexSide 1 (regularCutSide v a S) i := by
  obtain ⟨B, near⟩ := (nearTraceRegion_side_iff_vertex_labels v m p dim i x).mp tracks
  obtain ⟨L, onFrontier⟩ := exists_frontier_label_near (S := S) v m a ambient (B + R)
  obtain ⟨N, far⟩ := eventually_far_from_regular_frontier v m a p δ Q (B + L) hyp convex cut e x outside
  refine ⟨N, fun n hn z close => ?_⟩
  obtain ⟨y, hy, dist⟩ := near n
  have nearby : (O).d y.2.out z.2.out ≤ B + R :=
    ((O).triangle _ ((repr x).pt n) _).trans (Nat.add_le_add ((O).symm _ _ |>.trans_le dist) close)
  by_contra missed
  obtain ⟨w, on, close⟩ := onFrontier i hy missed nearby
  exact (far n hn w on).not_ge (((O).triangle _ y.2.out _).trans (Nat.add_le_add dist close))

/-- Each pole of a periodic trace follows either closed half of the
boundary, since a frontier vertex has an adjacent vertex across the cut. -/
theorem nearTraceRegion_side_of_nearRegularTrace (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    (i : Bool) {x : BoundaryAtOne} (near : NearRegularTrace v a p m x) :
    NearTraceRegion v m (cutGeodesicSide v 1 p i) x := by
  obtain ⟨B, track⟩ := near
  obtain ⟨L, step⟩ := exists_adjacent_label_bound v m
  refine (nearTraceRegion_side_iff_vertex_labels v m p dim i x).mpr ⟨B + L, fun n => ?_⟩
  obtain ⟨z, hz, u, active, close⟩ := track n
  by_cases atU : u ∈ cutVertexSide 1 (regularCutSide v a S) i
  · exact ⟨u, atU, close.trans (Nat.le_add_right ..)⟩
  · have frontierU : u ∈ RegularFrontier := activeVertex_mem_frontier_of_mem_cutGeodesicTrace v 1 p hz active
    obtain ⟨w, adj, separates⟩ := frontierU
    have opposite : ¬ (u ∈ cutVertexSide 1 (regularCutSide v a S) i ↔
        w ∈ cutVertexSide 1 (regularCutSide v a S) i) := by
      cases i
      · exact fun same => separates (not_iff_not.mp same)
      · exact separates
    have atW : w ∈ cutVertexSide 1 (regularCutSide v a S) i := by
      by_contra missed
      exact opposite (iff_of_false atU missed)
    exact ⟨w, atW, ((O).triangle _ u.2.out _).trans (Nat.add_le_add close (step adj))⟩

/-- A boundary ray follows both sides exactly at a pole of the regular
trace. Away from a pole its bounded-near vertices choose a unique side. -/
theorem nearTraceRegion_both_sides_iff (ambient : (D).Preconnected) (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    (δ Q : ℕ) (hyp : Geometry.Rips.FourPoint (Geometry.wordDistance m) δ)
    (convex : IsQuasiconvex m (letI := Geometry.Electric.Combing.toGroup G; Subgroup.zpowers a) Q)
    (cut : FiniteCut (liftedGraph v a) S) (e : RegularCutEdge v a S) (x : BoundaryAtOne) :
    (NearTraceRegion v m (cutGeodesicSide v 1 p false) x ∧
      NearTraceRegion v m (cutGeodesicSide v 1 p true) x) ↔ NearRegularTrace v a p m x := by
  constructor
  · rintro ⟨left, right⟩
    by_contra outside
    obtain ⟨B, alongRight⟩ := (nearTraceRegion_side_iff_vertex_labels v m p dim true x).mp right
    obtain ⟨N, liesLeft⟩ := eventually_vertices_on_side_near_ray v m a p ambient dim δ Q B hyp convex cut e
      false x outside left
    obtain ⟨z, atRight, close⟩ := alongRight N
    exact liesLeft N le_rfl z close atRight
  · intro near
    exact ⟨nearTraceRegion_side_of_nearRegularTrace v m a p dim false near,
      nearTraceRegion_side_of_nearRegularTrace v m a p dim true near⟩

/-- Word labels of all lifted vertices on a given side of the cut. -/
def cutSideLabels (A : Set Vertex) (i : Bool) : Set G :=
  (fun y : Vertex => y.2.out) '' cutVertexSide 1 A i

omit [Fintype V] in
theorem regular_cutSideLabels_nonempty (e : RegularCutEdge v a S) (i : Bool) :
    (cutSideLabels (regularCutSide v a S) i).Nonempty := by
  cases i
  · exact ⟨e.val.2.2.out, e.val.2, e.property.2.2, rfl⟩
  · exact ⟨e.val.1.2.out, e.val.1, e.property.2.1, rfl⟩

omit [Fintype V] in
private theorem translateVertex_mem_regular_side (g : ℤ) (i : Bool) (u : Vertex) :
    translateVertex (a ^ g) u ∈ cutVertexSide 1 (regularCutSide v a S) i ↔
      u ∈ cutVertexSide 1 (regularCutSide v a S) i := by
  have same : translateVertex (a ^ g) u ∈ regularCutSide v a S ↔ u ∈ regularCutSide v a S := by
    change identityGraphToCoset v a (translateVertex (a ^ g) u) ∈ S ↔ identityGraphToCoset v a u ∈ S
    rw [project_translate]
  cases i
  · exact not_congr same
  · exact same

include p in
private theorem regular_cutSideLabels_step_near_cyclic (ambient : (D).Preconnected)
    (cut : FiniteCut (liftedGraph v a) S) (e : RegularCutEdge v a S) :
    ∃ L : ℕ, ∀ (i : Bool) (x y : G), (O).d x y = 1 →
      x ∈ cutSideLabels (regularCutSide v a S) i → y ∉ cutSideLabels (regularCutSide v a S) i →
      ∃ k : ℤ, (O).d x (a ^ k) ≤ L := by
  obtain ⟨B, nearPower, _⟩ := active_vertices_regular_trace_near_powers v a m cut e p
  obtain ⟨L, onFrontier⟩ := exists_frontier_label_near (S := S) v m a ambient 1
  refine ⟨L + B, fun i x y step hx hy => ?_⟩
  obtain ⟨u, inU, eq⟩ := hx
  change u.2.out = x at eq
  let z : Vertex := (u.1, Geometry.Schreier.vertex 1 y)
  have label : z.2.out = y := identityCoset_injective (Quotient.out_eq (Geometry.Schreier.vertex 1 y))
  have outZ : z ∉ cutVertexSide 1 (regularCutSide v a S) i := fun belongs => hy ⟨z, belongs, label⟩
  have len : (O).d u.2.out z.2.out ≤ 1 := by rw [eq, label, step]
  obtain ⟨w, on, near⟩ := onFrontier i inU outZ len
  obtain ⟨t, atTrace, active⟩ := (mem_frontier_iff_active_on_cutGeodesicTrace v 1 p w).mp on
  obtain ⟨k, close⟩ := nearPower t atTrace w active
  refine ⟨k, ((O).triangle _ w.2.out _).trans (Nat.add_le_add ?_ (((O).symm _ _).trans_le close))⟩
  simpa only [eq] using near

include p in
/-- The vertex labels of either side of a periodic cut form a
quasiconvex subset of the ordinary word metric. -/
theorem quasiconvex_regular_cutSideLabels (ambient : (D).Preconnected) (δ Q : ℕ)
    (hyp : Geometry.Rips.FourPoint (Geometry.wordDistance m) δ)
    (convex : IsQuasiconvex m (letI := Geometry.Electric.Combing.toGroup G; Subgroup.zpowers a) Q)
    (cut : FiniteCut (liftedGraph v a) S) (e : RegularCutEdge v a S) (i : Bool) :
    ∃ P : ℕ, SetConvex (Geometry.wordDistance m) (cutSideLabels (regularCutSide v a S) i) P := by
  let H := (letI := Geometry.Electric.Combing.toGroup G; Subgroup.zpowers a)
  let U := cutSideLabels (regularCutSide v a S) i
  have stable (g : G) (hg : g ∈ H) (x : G) : g * x ∈ U ↔ x ∈ U := by
    obtain ⟨k, rfl⟩ := (mem_zpowers_iff_project a g).mp hg
    constructor
    · rintro ⟨u, atU, eq⟩
      refine ⟨translateVertex (a ^ (-k)) u, (translateVertex_mem_regular_side (S := S) v a (-k) i u).mpr atU, ?_⟩
      change u.2.out = a ^ k * x at eq
      change (translateVertex (a ^ (-k)) u).2.out = x
      rw [translated_vertex_out, eq, zpow_neg, inv_mul_cancel_left]
    · rintro ⟨u, atU, rfl⟩
      exact ⟨translateVertex (a ^ k) u, (translateVertex_mem_regular_side (S := S) v a k i u).mpr atU,
        translated_vertex_out _ _⟩
  obtain ⟨u, hu⟩ := regular_cutSideLabels_nonempty v a e i
  obtain ⟨L, near⟩ := regular_cutSideLabels_step_near_cyclic v m a p ambient cut e
  have switches (x y : G) (step : (O).d x y = 1) (cross : Geometry.Walls.changes x y U) :
      ∃ z ∈ H, (O).d x z ≤ L + 1 := by
    by_cases hx : x ∈ U
    · have hy : y ∉ U := fun hy => cross ⟨fun _ => hy, fun _ => hx⟩
      obtain ⟨k, close⟩ := near i x y step hx hy
      exact ⟨a ^ k, (mem_zpowers_iff_project a _).mpr ⟨k, rfl⟩, close.trans (Nat.le_add_right ..)⟩
    · have hy : y ∈ U := by by_contra out; exact cross (iff_of_false hx out)
      obtain ⟨k, close⟩ := near i y x (((O).symm _ _).trans step) hy hx
      refine ⟨a ^ k, (mem_zpowers_iff_project a _).mpr ⟨k, rfl⟩, ((O).triangle _ y _).trans ?_⟩
      rw [step]
      simpa only [Nat.add_comm L 1] using Nat.add_le_add_left close 1
  exact ⟨_, Geometry.Walls.halfspace_convex m δ hyp H Q convex U u hu stable (L + 1) switches⟩

/-- Tracking both sides gives tracking of their intersection if the ray is
outside the cyclic limit set of the second side's trace. -/
private theorem nearTraceRegion_inter_of_not_near_regular_trace {A : Set Vertex}
    (q : CutEdge v 1 A → EdgePosition) (ambient : (D).Preconnected)
    (dim : ∀ F ∈ K.faces, F.card ≤ 3) (δ Q : ℕ) (hyp : Geometry.Rips.FourPoint (Geometry.wordDistance m) δ)
    (convex : IsQuasiconvex m (letI := Geometry.Electric.Combing.toGroup G; Subgroup.zpowers a) Q)
    (cut : FiniteCut (liftedGraph v a) S) (e : RegularCutEdge v a S)
    (i j : Bool) (x : BoundaryAtOne) (outside : ¬ NearRegularTrace v a p m x)
    (left : NearTraceRegion v m (cutGeodesicSide v 1 q i) x)
    (right : NearTraceRegion v m (cutGeodesicSide v 1 p j) x) :
    NearTraceRegion v m (cutGeodesicSide v 1 q i ∩ cutGeodesicSide v 1 p j) x := by
  obtain ⟨B, nearA⟩ := (nearTraceRegion_side_iff_vertex_labels v m q dim i x).mp left
  obtain ⟨N, onB⟩ := eventually_vertices_on_side_near_ray v m a p ambient dim δ Q B hyp convex cut e j x outside right
  refine ⟨N + B, fun n => ?_⟩
  let k := max N n
  obtain ⟨y, there, close⟩ := nearA k
  have here := onB k (Nat.le_max_left N n) y close
  have gap : (O).d ((repr x).pt n) ((repr x).pt k) ≤ N := by
    rw [(repr x).iso n k (Nat.le_max_right N n)]
    dsimp only [k]
    omega
  exact ⟨pointOfVertex v y, ⟨(vertex_mem_cutGeodesicSide_iff v 1 q i y).mpr there,
    (vertex_mem_cutGeodesicSide_iff v 1 p j y).mpr here⟩, y, vertex_active_at_own_point v y,
    ((O).triangle _ ((repr x).pt k) _).trans (Nat.add_le_add gap close)⟩

/-- For two periodic traces with disjoint cyclic limit sets, the boundary
rays tracked by a corner are exactly those tracked by both prescribed
sides. No local minimality or intersection hypothesis is needed here. -/
theorem nearTraceRegion_regular_corner_iff (b : G) {U : Set (V × Geometry.Schreier.Vertex b)}
    (q : RegularCutEdge v b U → EdgePosition) (ambient : (D).Preconnected)
    (dim : ∀ F ∈ K.faces, F.card ≤ 3) (δ QA QB : ℕ) (hyp : Geometry.Rips.FourPoint (Geometry.wordDistance m) δ)
    (convexA : IsQuasiconvex m (letI := Geometry.Electric.Combing.toGroup G; Subgroup.zpowers a) QA)
    (convexB : IsQuasiconvex m (letI := Geometry.Electric.Combing.toGroup G; Subgroup.zpowers b) QB)
    (trivial : ∀ i j : ℤ, a ^ i = b ^ j → a ^ i = 1)
    (cutA : FiniteCut (liftedGraph v a) S) (cutB : FiniteCut (liftedGraph v b) U)
    (e : RegularCutEdge v a S) (d : RegularCutEdge v b U) (i j : Bool) (x : BoundaryAtOne) :
    NearTraceRegion v m (cutGeodesicSide v 1 p i ∩ cutGeodesicSide v 1 q j) x ↔
      NearTraceRegion v m (cutGeodesicSide v 1 p i) x ∧ NearTraceRegion v m (cutGeodesicSide v 1 q j) x := by
  constructor
  · intro near
    exact ⟨NearTraceRegion.mono v near inter_subset_left, NearTraceRegion.mono v near inter_subset_right⟩
  · rintro ⟨left, right⟩
    by_cases followsB : NearRegularTrace v b q m x
    · have outsideA : ¬ NearRegularTrace v a p m x := fun followsA =>
        Set.disjoint_left.mp (disjoint_nearRegularTrace_of_trivial_common_period v m a b trivial cutA cutB e d p q)
          followsA followsB
      rw [inter_comm]
      exact nearTraceRegion_inter_of_not_near_regular_trace v m a p q ambient dim δ QA hyp convexA
        cutA e j i x outsideA right left
    · exact nearTraceRegion_inter_of_not_near_regular_trace v m b q p ambient dim δ QB hyp convexB
        cutB d i j x followsB left right

end

end WellNestedWordProblem.AnnulusSplitting.Tracks

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.eventually_vertices_on_side_near_ray
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.nearTraceRegion_regular_corner_iff
