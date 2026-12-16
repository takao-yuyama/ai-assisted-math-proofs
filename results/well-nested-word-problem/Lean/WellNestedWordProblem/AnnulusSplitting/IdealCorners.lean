import WellNestedWordProblem.AnnulusSplitting.BoundaryTracking
import WellNestedWordProblem.AnnulusSplitting.ContactCorners
import WellNestedWordProblem.AnnulusSplitting.TraceDifferencePoles

/-! The ideal boundary of a corner can be read from arbitrarily deep
Gromov products with the active labels of that corner. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.RayBoundary WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.SequenceBoundary

noncomputable section

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusIdealCorners {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G T : Type} [Fintype V] [DecidableEq V] [Group G] {ev : T → G}
variable {K : AbstractSimplicialComplex V} (v : Voltage K G) (m : Marking ev)

local notation "Vertex" => (V × Geometry.Schreier.Vertex (1 : G))
local notation "O" => Geometry.wordDistance m
local notation "BoundaryAtOne" => Geometry.RayBoundary.Boundary (Geometry.wordDistance m) (1 : G)

/-- Boundary accumulation of an ambient set of word labels in the
Gromov-product model. -/
def boundaryAccumulationOfLabels (A : Set G) : Set BoundaryAtOne :=
  {x | ∀ k : ℕ, ∃ n ≥ k, ∃ g ∈ A, Deep (Geometry.wordDistance m) 1 k ((repr x).pt n) g}

private theorem boundaryAccumulationOfLabels_of_tracking {A : Set G} {x : BoundaryAtOne}
    (B : ℕ) (tracks : ∀ n : ℕ, ∃ g ∈ A, (O).d ((repr x).pt n) g ≤ B) :
    x ∈ boundaryAccumulationOfLabels m A := by
  intro k
  let n := k + B
  obtain ⟨g, hg, close⟩ := tracks n
  refine ⟨n, Nat.le_add_right .., g, hg, ?_⟩
  have lower := (O).triangle 1 g ((repr x).pt n)
  rw [(repr x).rad, (O).symm g ((repr x).pt n)] at lower
  unfold Deep
  rw [(repr x).rad]
  dsimp only [n] at *
  omega

private theorem exists_uniform_tracking_of_quasiconvex_labels (δ P : ℕ) (hyp : Geometry.Rips.FourPoint (Geometry.wordDistance m) δ)
    {A : Set G} (convex : SetConvex (Geometry.wordDistance m) A P) (nonempty : A.Nonempty) :
    ∃ R : ℕ, ∀ x ∈ boundaryAccumulationOfLabels m A, ∀ n : ℕ,
      ∃ g ∈ A, (O).d ((repr x).pt n) g ≤ R := by
  obtain ⟨u, hu⟩ := nonempty
  let B := (O).d 1 u
  refine ⟨2 * δ + (3 * B + δ + P), fun x hit n => ?_⟩
  let r := repr x
  obtain ⟨j, nj, g, hg, deep⟩ := hit n
  obtain ⟨a, first, last, len⟩ := Geometry.OrdinaryHyperbolicity.geodesic m 1 g
  have long : n ≤ a.n := by
    have lower := (O).triangle 1 g (r.pt j)
    rw [r.rad, (O).symm g (r.pt j)] at lower
    change Deep (Geometry.wordDistance m) 1 n (r.pt j) g at deep
    unfold Deep at deep
    rw [r.rad] at deep
    rw [len]
    omega
  have estimate := fellow hyp (r.seg j) a (r.start.trans first.symm) n nj long (by
    change 2 * n + (O).d (r.pt j) (a.v a.n) ≤ j + a.n
    change a.v a.n = g at last
    rw [last, len]
    change Deep (Geometry.wordDistance m) 1 n (r.pt j) g at deep
    unfold Deep at deep
    rw [r.rad] at deep
    exact deep)
  have start : ∃ z ∈ A, (O).d a.first z ≤ B := ⟨u, hu, first.symm ▸ le_rfl⟩
  have finish : ∃ z ∈ A, (O).d a.last z ≤ B := ⟨g, hg, by rw [last, (O).refl]; exact Nat.zero_le _⟩
  obtain ⟨h, hh, near⟩ := Geometry.Walls.thick_arc m δ hyp A P convex B a start finish n long
  exact ⟨h, hh, ((O).triangle _ (a.v n) _).trans (Nat.add_le_add estimate near)⟩

/-- A quasiconvex label set has a closed set of boundary accumulation
points. -/
theorem isClosed_boundaryAccumulationOfLabels (δ P : ℕ) (hyp : Geometry.Rips.FourPoint (Geometry.wordDistance m) δ)
    {A : Set G} (convex : SetConvex (Geometry.wordDistance m) A P) (nonempty : A.Nonempty) :
    IsClosed (boundaryAccumulationOfLabels m A) := by
  obtain ⟨R, uniform⟩ := exists_uniform_tracking_of_quasiconvex_labels m δ P hyp convex nonempty
  apply closure_subset_iff_isClosed.mp
  intro x hx
  refine boundaryAccumulationOfLabels_of_tracking m (2 * δ + R) (fun n => ?_)
  obtain ⟨y, close, inA⟩ := mem_closure_iff_nhds.mp hx _ (cone_nhds δ hyp x n)
  obtain ⟨g, hg, bound⟩ := uniform y inA n
  have near := synchronized δ hyp (repr x) (repr y) n close
  exact ⟨g, hg, ((O).triangle _ ((repr y).pt n) _).trans (Nat.add_le_add near bound)⟩

/-- Labels of active vertices of points in a region of the regular cover. -/
def regionLabels (W : Set (CosetCover v (1 : G))) : Set G :=
  {g | ∃ z ∈ W, ∃ u : Vertex, activeVertex v 1 z u ∧ u.2.out = g}

/-- Ideal boundary read from the active labels of the region. -/
abbrev regionIdealBoundary (W : Set (CosetCover v (1 : G))) : Set BoundaryAtOne :=
  boundaryAccumulationOfLabels m (regionLabels v W)

theorem regionIdealBoundary_mono {W W' : Set (CosetCover v (1 : G))} (within : W ⊆ W') :
    regionIdealBoundary v m W ⊆ regionIdealBoundary v m W' := by
  intro x hx k
  obtain ⟨n, hn, g, ⟨z, hz, u, active, eq⟩, deep⟩ := hx k
  exact ⟨n, hn, g, ⟨z, within hz, u, active, eq⟩, deep⟩

theorem mem_regionIdealBoundary_of_nearTraceRegion {W : Set (CosetCover v (1 : G))} {x : BoundaryAtOne}
    (near : NearTraceRegion v m W x) : x ∈ regionIdealBoundary v m W := by
  obtain ⟨B, tracks⟩ := near
  refine boundaryAccumulationOfLabels_of_tracking m B (fun n => ?_)
  obtain ⟨z, hz, u, active, close⟩ := tracks n
  exact ⟨u.2.out, ⟨z, hz, u, active, rfl⟩, close⟩

variable (a : G) {S : Set (V × Geometry.Schreier.Vertex a)} (p : RegularCutEdge v a S → EdgePosition)

/-- Either side's ideal boundary is the boundary accumulation of its
set of same-side vertex labels. -/
theorem regionIdealBoundary_side_eq_labelBoundary {A : Set Vertex} (r : CutEdge v 1 A → EdgePosition)
    (dim : ∀ F ∈ K.faces, F.card ≤ 3) (i : Bool) :
    regionIdealBoundary v m (cutGeodesicSide v 1 r i) = boundaryAccumulationOfLabels m (cutSideLabels A i) := by
  ext x
  constructor
  · intro hit k
    obtain ⟨L, approx⟩ := exists_same_side_vertex_near_active_label v m r dim i
    obtain ⟨n, hn, _, ⟨z, hz, u, active, rfl⟩, deep⟩ := hit (k + L)
    obtain ⟨w, hw, close⟩ := approx hz active
    refine ⟨n, (Nat.le_add_right k L).trans hn, w.2.out, ⟨w, hw, rfl⟩, ?_⟩
    have end' := (O).triangle 1 w.2.out u.2.out
    rw [(O).symm w.2.out u.2.out] at end'
    have bridge := (O).triangle ((repr x).pt n) u.2.out w.2.out
    unfold Deep at deep ⊢
    omega
  · intro hit k
    obtain ⟨n, hn, g, ⟨y, hy, rfl⟩, deep⟩ := hit k
    refine ⟨n, hn, y.2.out, ⟨(fiberAtVertex v 1 y.1 y.2).val, ?_, y, vertex_active_at_own_point v y, rfl⟩, deep⟩
    exact (vertex_mem_cutGeodesicSide_iff v 1 r i y).mpr hy

theorem mem_regionIdealBoundary_regular_side_iff (ambient : (liftedGraph v (1 : G)).Preconnected)
    (dim : ∀ F ∈ K.faces, F.card ≤ 3) (δ Q : ℕ) (hyp : Geometry.Rips.FourPoint (Geometry.wordDistance m) δ)
    (convex : IsQuasiconvex m (letI := Geometry.Electric.Combing.toGroup G; Subgroup.zpowers a) Q)
    (cut : FiniteCut (liftedGraph v a) S) (e : RegularCutEdge v a S) (i : Bool) (x : BoundaryAtOne) :
    x ∈ regionIdealBoundary v m (cutGeodesicSide v 1 p i) ↔ NearTraceRegion v m (cutGeodesicSide v 1 p i) x := by
  constructor
  · intro hit
    obtain ⟨P, sideConvex⟩ := quasiconvex_regular_cutSideLabels v m a p ambient δ Q hyp convex cut e i
    rw [regionIdealBoundary_side_eq_labelBoundary v m p dim i] at hit
    obtain ⟨R, uniform⟩ := exists_uniform_tracking_of_quasiconvex_labels m δ P hyp sideConvex
      (regular_cutSideLabels_nonempty v a e i)
    refine (nearTraceRegion_side_iff_vertex_labels v m p dim i x).mpr ⟨R, fun n => ?_⟩
    obtain ⟨g, ⟨y, hy, rfl⟩, close⟩ := uniform x hit n
    exact ⟨y, hy, close⟩
  · exact mem_regionIdealBoundary_of_nearTraceRegion v m

private theorem union_regionIdealBoundary_regular_sides (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    (e : RegularCutEdge v a S) :
    regionIdealBoundary v m (cutGeodesicSide v 1 p false) ∪
      regionIdealBoundary v m (cutGeodesicSide v 1 p true) = univ := by
  apply eq_univ_of_forall
  intro x
  change x ∈ regionIdealBoundary v m (cutGeodesicSide v 1 p false) ∨
    x ∈ regionIdealBoundary v m (cutGeodesicSide v 1 p true)
  rw [regionIdealBoundary_side_eq_labelBoundary v m p dim false, regionIdealBoundary_side_eq_labelBoundary v m p dim true]
  by_contra misses
  obtain ⟨k₀, miss₀⟩ := not_forall.mp (fun hit => misses (Or.inl hit))
  obtain ⟨k₁, miss₁⟩ := not_forall.mp (fun hit => misses (Or.inr hit))
  let n := max k₀ k₁
  let u : Vertex := (e.val.1.1, Geometry.Schreier.vertex 1 ((repr x).pt n))
  have label : u.2.out = (repr x).pt n := identityCoset_injective (Quotient.out_eq (Geometry.Schreier.vertex 1 ((repr x).pt n)))
  have deep (k : ℕ) (kn : k ≤ n) : Deep (Geometry.wordDistance m) 1 k ((repr x).pt n) u.2.out := by
    unfold Deep
    rw [label, (O).refl, (repr x).rad]
    omega
  by_cases inside : u ∈ regularCutSide v a S
  · exact miss₁ ⟨n, Nat.le_max_right .., u.2.out, ⟨u, inside, rfl⟩, deep k₁ (Nat.le_max_right ..)⟩
  · exact miss₀ ⟨n, Nat.le_max_left .., u.2.out, ⟨u, inside, rfl⟩, deep k₀ (Nat.le_max_left ..)⟩

/-- The two closed sets at infinity cover the entire boundary and meet
exactly in the limit set of the cyclic subgroup defining the trace. -/
theorem regular_side_ideal_boundaries (ambient : (liftedGraph v (1 : G)).Preconnected)
    (dim : ∀ F ∈ K.faces, F.card ≤ 3) (δ Q : ℕ) (hyp : Geometry.Rips.FourPoint (Geometry.wordDistance m) δ)
    (convex : IsQuasiconvex m (letI := Geometry.Electric.Combing.toGroup G; Subgroup.zpowers a) Q)
    (cut : FiniteCut (liftedGraph v a) S) (e : RegularCutEdge v a S) :
    let A := regionIdealBoundary v m (cutGeodesicSide v 1 p false)
    let B := regionIdealBoundary v m (cutGeodesicSide v 1 p true)
    IsClosed A ∧ IsClosed B ∧ A ∪ B = univ ∧
      A ∩ B = limitSet m (letI := Geometry.Electric.Combing.toGroup G; Subgroup.zpowers a) := by
  have closed (i : Bool) : IsClosed (regionIdealBoundary v m (cutGeodesicSide v 1 p i)) := by
    obtain ⟨P, sideConvex⟩ := quasiconvex_regular_cutSideLabels v m a p ambient δ Q hyp convex cut e i
    rw [regionIdealBoundary_side_eq_labelBoundary v m p dim i]
    exact isClosed_boundaryAccumulationOfLabels m δ P hyp sideConvex (regular_cutSideLabels_nonempty v a e i)
  refine ⟨closed false, closed true, union_regionIdealBoundary_regular_sides v m a p dim e, ?_⟩
  ext x
  change (_ ∧ _) ↔ _
  rw [mem_regionIdealBoundary_regular_side_iff v m a p ambient dim δ Q hyp convex cut e false x,
    mem_regionIdealBoundary_regular_side_iff v m a p ambient dim δ Q hyp convex cut e true x,
    nearTraceRegion_both_sides_iff v m a p ambient dim δ Q hyp convex cut e x,
    nearRegularTrace_iff_mem_cyclicLimitSet v a p m cut e x]

/-- The ideal boundary of a corner is the intersection of the two
side boundaries, also at a pole of either of the disjoint cyclic limit sets. -/
theorem regionIdealBoundary_regular_corner (b : G) {U : Set (V × Geometry.Schreier.Vertex b)}
    (q : RegularCutEdge v b U → EdgePosition) (ambient : (liftedGraph v (1 : G)).Preconnected)
    (dim : ∀ F ∈ K.faces, F.card ≤ 3) (δ QA QB : ℕ) (hyp : Geometry.Rips.FourPoint (Geometry.wordDistance m) δ)
    (convexA : IsQuasiconvex m (letI := Geometry.Electric.Combing.toGroup G; Subgroup.zpowers a) QA)
    (convexB : IsQuasiconvex m (letI := Geometry.Electric.Combing.toGroup G; Subgroup.zpowers b) QB)
    (trivial : ∀ i j : ℤ, a ^ i = b ^ j → a ^ i = 1)
    (cutA : FiniteCut (liftedGraph v a) S) (cutB : FiniteCut (liftedGraph v b) U)
    (e : RegularCutEdge v a S) (d : RegularCutEdge v b U) (i j : Bool) :
    regionIdealBoundary v m (cutGeodesicSide v 1 p i ∩ cutGeodesicSide v 1 q j) =
      regionIdealBoundary v m (cutGeodesicSide v 1 p i) ∩ regionIdealBoundary v m (cutGeodesicSide v 1 q j) := by
  ext x
  constructor
  · intro hit
    exact ⟨regionIdealBoundary_mono v m inter_subset_left hit, regionIdealBoundary_mono v m inter_subset_right hit⟩
  · rintro ⟨left, right⟩
    have left' := (mem_regionIdealBoundary_regular_side_iff v m a p ambient dim δ QA hyp convexA cutA e i x).mp left
    have right' := (mem_regionIdealBoundary_regular_side_iff v m b q ambient dim δ QB hyp convexB cutB d j x).mp right
    apply mem_regionIdealBoundary_of_nearTraceRegion v m
    exact (nearTraceRegion_regular_corner_iff v m a p b q ambient dim δ QA QB hyp convexA convexB
      trivial cutA cutB e d i j x).mpr ⟨left', right'⟩

/-- In the intersection of two ideal corners, each change of side
restricts the intersection to the poles of that side's axis. -/
theorem regionIdealBoundary_regular_corner_intersections (b : G) {U : Set (V × Geometry.Schreier.Vertex b)}
    (q : RegularCutEdge v b U → EdgePosition) (ambient : (liftedGraph v (1 : G)).Preconnected)
    (dim : ∀ F ∈ K.faces, F.card ≤ 3) (δ QA QB : ℕ) (hyp : Geometry.Rips.FourPoint (Geometry.wordDistance m) δ)
    (convexA : IsQuasiconvex m (letI := Geometry.Electric.Combing.toGroup G; Subgroup.zpowers a) QA)
    (convexB : IsQuasiconvex m (letI := Geometry.Electric.Combing.toGroup G; Subgroup.zpowers b) QB)
    (trivial : ∀ i j : ℤ, a ^ i = b ^ j → a ^ i = 1)
    (cutA : FiniteCut (liftedGraph v a) S) (cutB : FiniteCut (liftedGraph v b) U)
    (e : RegularCutEdge v a S) (d : RegularCutEdge v b U) (i j k l : Bool) :
    let A := fun t => regionIdealBoundary v m (cutGeodesicSide v 1 p t)
    let B := fun t => regionIdealBoundary v m (cutGeodesicSide v 1 q t)
    let P := limitSet m (letI := Geometry.Electric.Combing.toGroup G; Subgroup.zpowers a)
    let Q := limitSet m (letI := Geometry.Electric.Combing.toGroup G; Subgroup.zpowers b)
    regionIdealBoundary v m (cutGeodesicSide v 1 p i ∩ cutGeodesicSide v 1 q j) ∩
      regionIdealBoundary v m (cutGeodesicSide v 1 p k ∩ cutGeodesicSide v 1 q l) =
        (if i = k then A i else P) ∩ (if j = l then B j else Q) := by
  have halfA := (regular_side_ideal_boundaries v m a p ambient dim δ QA hyp convexA cutA e).2.2.2
  have halfB := (regular_side_ideal_boundaries v m b q ambient dim δ QB hyp convexB cutB d).2.2.2
  have recombine {H : Bool → Set BoundaryAtOne} {L : Set BoundaryAtOne} (inter : H false ∩ H true = L)
      (s t : Bool) : H s ∩ H t = if s = t then H s else L := by
    cases s <;> cases t
    · simp
    · simpa using inter
    · simpa [inter_comm] using inter
    · simp
  dsimp only
  rw [regionIdealBoundary_regular_corner v m a p b q ambient dim δ QA QB hyp convexA convexB trivial cutA cutB e d i j,
    regionIdealBoundary_regular_corner v m a p b q ambient dim δ QA QB hyp convexA convexB trivial cutA cutB e d k l,
    inter_inter_inter_comm,
    recombine (H := fun t => regionIdealBoundary v m (cutGeodesicSide v 1 p t)) halfA i k,
    recombine (H := fun t => regionIdealBoundary v m (cutGeodesicSide v 1 q t)) halfB j l]

/-- For intersecting shortest traces the two poles of the first axis
belong to opposite ideal sides of the second axis. -/
theorem regular_poles_on_opposite_ideal_sides (b : G) {U : Set (V × Geometry.Schreier.Vertex b)}
    (q : RegularCutEdge v b U → EdgePosition) [SimplyConnectedSpace (Presentation.RegularCover v)]
    (ambient : (liftedGraph v (1 : G)).Preconnected) (oneEnd : Subsingleton (liftedGraph v (1 : G)).end)
    (dim : ∀ F ∈ K.faces, F.card ≤ 3) (δ : ℕ) (hyp : Geometry.Rips.FourPoint (Geometry.wordDistance m) δ)
    (liveA : Function.Injective (fun n : ℤ => a ^ n)) (liveB : Function.Injective (fun n : ℤ => b ^ n))
    (trivial : ∀ i j : ℤ, a ^ i = b ^ j → a ^ i = 1)
    (cutA : FiniteCut (liftedGraph v a) S) (cutB : FiniteCut (liftedGraph v b) U)
    (e : RegularCutEdge v a S) (d : RegularCutEdge v b U)
    (joinA : (regularMidpointGraph v a S).Preconnected) (joinB : (regularMidpointGraph v b U).Preconnected)
    (minA : LocallyShortestRegularCut v (regularCutSide v a S) p)
    (minB : LocallyShortestRegularCut v (regularCutSide v b U) q)
    (meet : (cutGeodesicTrace v 1 p ∩ cutGeodesicTrace v 1 q).Nonempty)
    {positive negative : BoundaryAtOne}
    (along : Shadows m (repr positive) (fun n => a ^ n))
    (against : Shadows m (repr negative) (fun n => a⁻¹ ^ n)) :
    ∃ i j : Bool, i ≠ j ∧ positive ∈ regionIdealBoundary v m (cutGeodesicSide v 1 q i) ∧
      negative ∈ regionIdealBoundary v m (cutGeodesicSide v 1 q j) := by
  let W := cutGeodesicTrace v 1 p \ cutGeodesicTrace v 1 q
  obtain ⟨xp, xpIn, xm, xmIn, bp, bm, apart, positiveSide, negativeSide, longP, longM, _⟩ :=
    exists_regular_trace_tails_on_opposite_sides_of_intersection v a b ambient oneEnd dim liveA liveB
      trivial cutA cutB e d p q joinA joinB minA minB meet
  obtain ⟨up, _, um, _, i, j, iSide, jSide, nearP, nearM, classify, _⟩ :=
    exists_regular_trace_difference_tail_sides v a b p q m δ hyp dim liveA trivial cutA cutB joinA e along against
  refine ⟨i, j, ?_, mem_regionIdealBoundary_of_nearTraceRegion v m (NearTraceRegion.mono v nearP iSide),
    mem_regionIdealBoundary_of_nearTraceRegion v m (NearTraceRegion.mono v nearM jSide)⟩
  intro equal
  have onI (z : CosetCover v (1 : G)) (hz : ¬ IsCompact (closure (connectedComponentIn W z))) :
      connectedComponentIn W z ⊆ cutGeodesicSide v 1 q i := by
    rcases classify z hz with onP | onM
    · exact onP.symm ▸ iSide
    · exact onM.symm ▸ (equal.symm ▸ jSide)
  have sign_unique (k l : Bool) {z : CosetCover v (1 : G)}
      (here : z ∈ cutGeodesicSide v 1 q k) (there : z ∈ cutGeodesicSide v 1 q l) : k = l := by
    cases k <;> cases l
    · rfl
    · exact (Set.disjoint_left.mp (disjoint_cutGeodesicSides v 1 q) there here).elim
    · exact (Set.disjoint_left.mp (disjoint_cutGeodesicSides v 1 q) here there).elim
    · rfl
  have atP : bp = i := sign_unique bp i (positiveSide (mem_connectedComponentIn xpIn))
    (onI xp longP (mem_connectedComponentIn xpIn))
  have atM : bm = i := sign_unique bm i (negativeSide (mem_connectedComponentIn xmIn))
    (onI xm longM (mem_connectedComponentIn xmIn))
  exact apart (atP.trans atM.symm)

end

end WellNestedWordProblem.AnnulusSplitting.Tracks

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.regionIdealBoundary_regular_corner
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.regular_side_ideal_boundaries
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.regionIdealBoundary_regular_corner_intersections
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.regular_poles_on_opposite_ideal_sides
