import WellNestedWordProblem.AnnulusSplitting.IdealCorners
import WellNestedWordProblem.AnnulusSplitting.SideObstaclePaths

/-! Compact changes and pole positions control the sides of a third
periodic trace near the ideal boundary of a corner. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.RayBoundary WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.SequenceBoundary

noncomputable section

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusCornerSubdivision {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G T : Type} [Fintype V] [DecidableEq V] [Group G] {ev : T → G}
variable {K : AbstractSimplicialComplex V} (v : Voltage K G) (m : Marking ev)

local notation "Cover" => CosetCover v (1 : G)
local notation "D" => liftedGraph v (1 : G)
local notation "O" => Geometry.wordDistance m
local notation "BoundaryAtOne" => Geometry.RayBoundary.Boundary (Geometry.wordDistance m) (1 : G)

/-- Removing a compact subset of the cover leaves every ideal boundary
point of a region in place. -/
theorem regionIdealBoundary_sdiff_compact {W L : Set Cover} (compact : IsCompact L) :
    regionIdealBoundary v m (W \ L) = regionIdealBoundary v m W := by
  refine (regionIdealBoundary_mono v m sdiff_subset).antisymm ?_
  intro x there k
  obtain ⟨B, bound⟩ := exists_label_radius_of_compact v m compact
  let s := max k (B + 1)
  obtain ⟨n, hn, _, ⟨z, hz, u, active, rfl⟩, deep⟩ := there s
  have triangle := (O).triangle 1 u.2.out ((repr x).pt n)
  rw [(O).symm u.2.out ((repr x).pt n)] at triangle
  have radial : s ≤ (O).d 1 u.2.out := by
    unfold Deep at deep
    omega
  have outside : z ∉ L := by
    intro inL
    exact (Nat.le_max_right k (B + 1)).not_gt (lt_of_le_of_lt radial (Nat.lt_succ_of_le (bound z inL u active)))
  refine ⟨n, (Nat.le_max_left ..).trans hn, u.2.out, ⟨z, ⟨hz, outside⟩, u, active, rfl⟩, ?_⟩
  have ks : k ≤ s := Nat.le_max_left ..
  unfold Deep at deep ⊢
  omega

private theorem disjoint_opposite_geodesic_sides {A : Set (V × Geometry.Schreier.Vertex (1 : G))}
    (p : CutEdge v 1 A → EdgePosition) (i : Bool) :
    Disjoint (cutGeodesicSide v 1 p i) (cutGeodesicSide v 1 p (!i)) := by
  cases i
  · exact (disjoint_cutGeodesicSides v 1 p).symm
  · exact disjoint_cutGeodesicSides v 1 p

private theorem mem_geodesic_side_or_opposite {A : Set (V × Geometry.Schreier.Vertex (1 : G))}
    (p : CutEdge v 1 A → EdgePosition) (dim : ∀ F ∈ K.faces, F.card ≤ 3) (i : Bool)
    {x : Cover} (off : x ∉ cutGeodesicTrace v 1 p) :
    x ∈ cutGeodesicSide v 1 p i ∨ x ∈ cutGeodesicSide v 1 p (!i) := by
  have sides : x ∈ cutGeodesicSide v 1 p true ∪ cutGeodesicSide v 1 p false :=
    compl_cutGeodesicTrace_eq_sides v 1 p dim ▸ (show x ∈ (cutGeodesicTrace v 1 p)ᶜ from off)
  cases i
  · exact Or.comm.mp sides
  · exact sides

section TwoCuts

variable {A C : Set (V × Geometry.Schreier.Vertex (1 : G))}
variable (p : CutEdge v 1 A → EdgePosition) (r : CutEdge v 1 C → EdgePosition)

local notation "X" => cutGeodesicTrace v 1 p
local notation "Z" => cutGeodesicTrace v 1 r
local notation "A[" i "]" => cutGeodesicSide v 1 p i
local notation "C[" i "]" => cutGeodesicSide v 1 r i

/-- A connected set that meets the first trace only on a prescribed
side of the second trace cannot enter the indicated corner when all
its meetings with the second trace are across the first trace. -/
theorem preconnected_avoids_geodesic_corner_of_trace_sides (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    (i j : Bool) {W : Set Cover} (connected : IsPreconnected W)
    (first : W ∩ X ⊆ C[j]) (second : W ∩ Z ⊆ A[!i])
    (meetsFirst : (W ∩ X).Nonempty) : Disjoint W (A[i] ∩ C[!j]) := by
  let U := A[i] ∩ C[!j]
  let L := A[!i] ∪ C[j]
  have openU : IsOpen U := (isOpen_cutGeodesicSide v 1 p dim i).inter (isOpen_cutGeodesicSide v 1 r dim (!j))
  have openL : IsOpen L := (isOpen_cutGeodesicSide v 1 p dim (!i)).union (isOpen_cutGeodesicSide v 1 r dim j)
  have disjoint : Disjoint U L := Set.disjoint_left.mpr (fun _ hu hl => hl.elim
    (fun there => Set.disjoint_left.mp (disjoint_opposite_geodesic_sides v p i) hu.1 there)
    (fun there => Set.disjoint_left.mp (disjoint_opposite_geodesic_sides v r j) there hu.2))
  have all : W ⊆ U ∪ L := by
    intro x hx
    by_cases h : x ∈ L
    · exact Or.inr h
    · have offX : x ∉ X := fun on => h (Or.inr (first ⟨hx, on⟩))
      have offZ : x ∉ Z := fun on => h (Or.inl (second ⟨hx, on⟩))
      have atA := (mem_geodesic_side_or_opposite v p dim i offX).resolve_right (fun bad => h (Or.inl bad))
      have atC := (mem_geodesic_side_or_opposite v r dim j offZ).resolve_left (fun bad => h (Or.inr bad))
      exact Or.inl ⟨atA, atC⟩
  have apart : W ∩ (U ∩ L) = ∅ := eq_empty_iff_forall_notMem.mpr
    (fun _ h => Set.disjoint_left.mp disjoint h.2.1 h.2.2)
  rcases (isPreconnected_iff_subset_of_disjoint.mp connected) U L openU openL all apart with bad | stays
  · obtain ⟨z, hz⟩ := meetsFirst
    exact (Set.disjoint_left.mp disjoint (bad hz.1) (Or.inr (first hz))).elim
  · exact Set.disjoint_left.mpr (fun _ hx hu => Set.disjoint_left.mp disjoint hu (stays hx))

end TwoCuts

variable (a : G) {S : Set (V × Geometry.Schreier.Vertex a)} (p : RegularCutEdge v a S → EdgePosition)

local notation "X" => cutGeodesicTrace v 1 p

/-- If each component following a pole belongs to a designated region,
the two regions contain the trace outside a compact set. -/
theorem exists_compact_of_regular_trace_pole_regions (δ : ℕ) (hyp : Geometry.Rips.FourPoint (Geometry.wordDistance m) δ)
    (live : Function.Injective (fun n : ℤ => a ^ n))
    (cut : FiniteCut (liftedGraph v a) S) (joined : (regularMidpointGraph v a S).Preconnected)
    (e : RegularCutEdge v a S) {L : Set Cover} (compact : IsCompact L)
    {positive negative : BoundaryAtOne}
    (along : Shadows m (repr positive) (fun n => a ^ n))
    (against : Shadows m (repr negative) (fun n => a⁻¹ ^ n))
    {U V' : Set Cover}
    (insideP : ∀ x, NearTraceRegion v m (connectedComponentIn (X \ L) x) positive →
      connectedComponentIn (X \ L) x ⊆ U)
    (insideM : ∀ x, NearTraceRegion v m (connectedComponentIn (X \ L) x) negative →
      connectedComponentIn (X \ L) x ⊆ V') :
    ∃ M : Set Cover, IsCompact M ∧ L ⊆ M ∧ X \ M ⊆ U ∪ V' := by
  obtain ⟨xp, _, xm, _, nearP, nearM, _, classify, _⟩ :=
    exists_regular_trace_tail_components_with_poles v a live p m δ hyp cut joined e compact along against
  obtain ⟨_, _, up, _, um, _, _, _, longP, longM, _, M, compactM, outside⟩ :=
    exists_regular_trace_tail_components v a live p cut joined e compact
  refine ⟨L ∪ M, compact.union compactM, subset_union_left, ?_⟩
  intro z hz
  have beyond : z ∉ L ∧ z ∉ M := not_or.mp hz.2
  obtain ⟨_, _, plus | minus⟩ := outside z ⟨hz.1, beyond.1⟩ beyond.2
  · rcases classify up longP with eq | eq
    · exact Or.inl (insideP xp nearP (eq ▸ plus.2))
    · exact Or.inr (insideM xm nearM (eq ▸ plus.2))
  · rcases classify um longM with eq | eq
    · exact Or.inl (insideP xp nearP (eq ▸ minus.2))
    · exact Or.inr (insideM xm nearM (eq ▸ minus.2))

/-- A connected region avoiding an axis lies on the side of any ideal
point which it follows, provided that point is outside the poles. -/
theorem subset_side_of_preconnected_near_ideal_point (ambient : (D).Preconnected)
    (dim : ∀ F ∈ K.faces, F.card ≤ 3) (δ Q : ℕ) (hyp : Geometry.Rips.FourPoint (Geometry.wordDistance m) δ)
    (convex : IsQuasiconvex m (letI := Geometry.Electric.Combing.toGroup G; Subgroup.zpowers a) Q)
    (cut : FiniteCut (liftedGraph v a) S) (e : RegularCutEdge v a S)
    (i : Bool) {x : BoundaryAtOne} (outside : x ∉ limitSet m (letI := Geometry.Electric.Combing.toGroup G; Subgroup.zpowers a))
    (atSide : x ∈ regionIdealBoundary v m (cutGeodesicSide v 1 p i))
    {W : Set Cover} (connected : IsPreconnected W) (avoids : W ⊆ Xᶜ) (near : NearTraceRegion v m W x) :
    W ⊆ cutGeodesicSide v 1 p i := by
  obtain ⟨j, onJ⟩ := exists_cutGeodesicSide_of_preconnected v 1 p dim connected avoids
  by_cases same : i = j
  · exact same.symm ▸ onJ
  have opposite := mem_regionIdealBoundary_of_nearTraceRegion v m (NearTraceRegion.mono v near onJ)
  have inter := (regular_side_ideal_boundaries v m a p ambient dim δ Q hyp convex cut e).2.2.2
  have both : x ∈ regionIdealBoundary v m (cutGeodesicSide v 1 p false) ∩
      regionIdealBoundary v m (cutGeodesicSide v 1 p true) := by
    cases i <;> cases j
    · exact (same rfl).elim
    · exact ⟨atSide, opposite⟩
    · exact ⟨opposite, atSide⟩
    · exact (same rfl).elim
  exact (outside (inter ▸ both)).elim

/-- The positive and negative power directions follow the positioned trace. -/
theorem signed_poles_near_regular_trace (δ : ℕ) (hyp : Geometry.Rips.FourPoint (Geometry.wordDistance m) δ)
    (live : Function.Injective (fun n : ℤ => a ^ n)) (cut : FiniteCut (liftedGraph v a) S)
    (joined : (regularMidpointGraph v a S).Preconnected) (e : RegularCutEdge v a S)
    {positive negative : BoundaryAtOne}
    (along : Shadows m (repr positive) (fun n => a ^ n))
    (against : Shadows m (repr negative) (fun n => a⁻¹ ^ n)) :
    NearRegularTrace v a p m positive ∧ NearRegularTrace v a p m negative := by
  obtain ⟨xp, _, xm, _, nearP, nearM, _⟩ :=
    exists_regular_trace_tail_components_with_poles v a live p m δ hyp cut joined e isCompact_empty along against
  exact ⟨NearTraceRegion.mono v nearP ((connectedComponentIn_subset (X \ ∅) xp).trans sdiff_subset),
    NearTraceRegion.mono v nearM ((connectedComponentIn_subset (X \ ∅) xm).trans sdiff_subset)⟩

/-- The traces of independent periods must meet if the first trace's
poles lie on opposite ideal sides of the second. -/
theorem regular_traces_meet_of_poles_on_opposite_ideal_sides
    (b : G) {U : Set (V × Geometry.Schreier.Vertex b)} (q : RegularCutEdge v b U → EdgePosition)
    (ambient : (D).Preconnected) (dim : ∀ F ∈ K.faces, F.card ≤ 3) (δ QB : ℕ)
    (hyp : Geometry.Rips.FourPoint (Geometry.wordDistance m) δ) (live : Function.Injective (fun n : ℤ => a ^ n))
    (convexB : IsQuasiconvex m (letI := Geometry.Electric.Combing.toGroup G; Subgroup.zpowers b) QB)
    (trivial : ∀ i j : ℤ, a ^ i = b ^ j → a ^ i = 1)
    (cutA : FiniteCut (liftedGraph v a) S) (cutB : FiniteCut (liftedGraph v b) U)
    (e : RegularCutEdge v a S) (d : RegularCutEdge v b U)
    (joined : (regularMidpointGraph v a S).Preconnected) (i j : Bool) (diff : i ≠ j)
    {positive negative : BoundaryAtOne}
    (along : Shadows m (repr positive) (fun n => a ^ n))
    (against : Shadows m (repr negative) (fun n => a⁻¹ ^ n))
    (atP : positive ∈ regionIdealBoundary v m (cutGeodesicSide v 1 q i))
    (atM : negative ∈ regionIdealBoundary v m (cutGeodesicSide v 1 q j)) :
    (X ∩ cutGeodesicTrace v 1 q).Nonempty := by
  by_contra misses
  have avoids : X ⊆ (cutGeodesicTrace v 1 q)ᶜ := fun x atX atY => misses ⟨x, atX, atY⟩
  have pathConnected := isPathConnected_cutGeodesicTrace v 1 p ⟨e⟩ joined
  have connected := pathConnected.isConnected.2
  obtain ⟨nearP, nearM⟩ := signed_poles_near_regular_trace v m a p δ hyp live cutA joined e along against
  have apart := disjoint_nearRegularTrace_of_trivial_common_period v m a b trivial cutA cutB e d p q
  have outside {w : BoundaryAtOne} (near : NearRegularTrace v a p m w) :
      w ∉ limitSet m (letI := Geometry.Electric.Combing.toGroup G; Subgroup.zpowers b) :=
    fun h => Set.disjoint_left.mp apart near ((nearRegularTrace_iff_mem_cyclicLimitSet v b q m cutB d w).mpr h)
  have left := subset_side_of_preconnected_near_ideal_point v m b q ambient dim δ QB hyp convexB cutB d i
    (outside nearP) atP connected avoids nearP
  have right := subset_side_of_preconnected_near_ideal_point v m b q ambient dim δ QB hyp convexB cutB d j
    (outside nearM) atM connected avoids nearM
  obtain ⟨x, hx⟩ := pathConnected.nonempty
  cases i <;> cases j
  · exact diff rfl
  · exact Set.disjoint_left.mp (disjoint_cutGeodesicSides v 1 q) (right hx) (left hx)
  · exact Set.disjoint_left.mp (disjoint_cutGeodesicSides v 1 q) (left hx) (right hx)
  · exact diff rfl

section ThirdCut

variable {A C : Set (V × Geometry.Schreier.Vertex (1 : G))}
variable (q : CutEdge v 1 A → EdgePosition) (r : CutEdge v 1 C → EdgePosition)

local notation "Y" => cutGeodesicTrace v 1 q
local notation "Z" => cutGeodesicTrace v 1 r
local notation "A[" i "]" => cutGeodesicSide v 1 q i
local notation "B[" i "]" => cutGeodesicSide v 1 p i
local notation "C[" i "]" => cutGeodesicSide v 1 r i

/-- A corner lies towards a prescribed ideal side of a third trace if,
outside a compact set, the first trace meets the second side only on
that third side and the third trace meets it only across the first. -/
theorem regionIdealBoundary_corner_subset_of_trace_sides (ambient : (D).Preconnected)
    (oneEnd : Subsingleton (D).end) (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    (live : Function.Injective (fun n : ℤ => a ^ n)) (cut : FiniteCut (liftedGraph v a) S)
    (joined : (regularMidpointGraph v a S).Preconnected) (e : RegularCutEdge v a S)
    (i j k : Bool) {L : Set Cover} (compact : IsCompact L)
    (first : (Y ∩ B[j]) \ L ⊆ C[k]) (third : (Z ∩ B[j]) \ L ⊆ A[!i])
    (far : ∀ E : Set Cover, IsCompact E → ((Y ∩ B[j]) \ E).Nonempty) :
    regionIdealBoundary v m (A[i] ∩ B[j]) ⊆ regionIdealBoundary v m C[k] := by
  obtain ⟨E, compactE, covered, paths⟩ := exists_regular_cut_geodesic_same_side_paths_outside_compact
    v a ambient oneEnd dim live cut joined e p compact
  obtain ⟨y, ⟨yY, yB⟩, outY⟩ := far E compactE
  rw [← regionIdealBoundary_sdiff_compact v m (W := A[i] ∩ B[j]) compactE]
  apply regionIdealBoundary_mono v m
  intro x hx
  obtain ⟨w, stays⟩ := paths j ⟨hx.1.2, hx.2⟩ ⟨yB, outY⟩
  let W := range w
  have connected : IsPreconnected W := isPreconnected_range w.continuous
  have inW : W ⊆ B[j] \ L := range_subset_iff.mpr stays
  have xW : x ∈ W := ⟨0, w.source⟩
  have yW : y ∈ W := ⟨1, w.target⟩
  have avoids := preconnected_avoids_geodesic_corner_of_trace_sides v q r dim i k connected
    (fun z hz => first ⟨⟨hz.2, (inW hz.1).1⟩, (inW hz.1).2⟩)
    (fun z hz => third ⟨⟨hz.2, (inW hz.1).1⟩, (inW hz.1).2⟩) ⟨y, yW, yY⟩
  have off : x ∉ Z := fun on => Set.disjoint_left.mp (disjoint_opposite_geodesic_sides v q i) hx.1.1
    (third ⟨⟨on, hx.1.2⟩, fun inL => hx.2 (covered inL)⟩)
  exact (mem_geodesic_side_or_opposite v r dim k off).resolve_right
    (fun other => Set.disjoint_left.mp avoids xW ⟨hx.1.1, other⟩)

end ThirdCut

section PrescribedCorners

variable (b c : G) {U : Set (V × Geometry.Schreier.Vertex b)} {J : Set (V × Geometry.Schreier.Vertex c)}
variable (q : RegularCutEdge v b U → EdgePosition) (r : RegularCutEdge v c J → EdgePosition)

local notation "Y" => cutGeodesicTrace v 1 q
local notation "Z" => cutGeodesicTrace v 1 r
local notation "B[" i "]" => cutGeodesicSide v 1 q i
local notation "C[" i "]" => cutGeodesicSide v 1 r i

/-- The ideal positions of both poles locate the trace past a compact
set. Each corresponding geometric corner contains points of the trace
outside every compact set. -/
theorem exists_compact_of_regular_trace_in_ideal_corners
    (ambient : (D).Preconnected) (dim : ∀ F ∈ K.faces, F.card ≤ 3) (δ QB QC : ℕ)
    (hyp : Geometry.Rips.FourPoint (Geometry.wordDistance m) δ) (live : Function.Injective (fun n : ℤ => a ^ n))
    (convexB : IsQuasiconvex m (letI := Geometry.Electric.Combing.toGroup G; Subgroup.zpowers b) QB)
    (convexC : IsQuasiconvex m (letI := Geometry.Electric.Combing.toGroup G; Subgroup.zpowers c) QC)
    (trivialAB : ∀ i j : ℤ, a ^ i = b ^ j → a ^ i = 1)
    (trivialAC : ∀ i j : ℤ, a ^ i = c ^ j → a ^ i = 1)
    (cutA : FiniteCut (liftedGraph v a) S) (cutB : FiniteCut (liftedGraph v b) U) (cutC : FiniteCut (liftedGraph v c) J)
    (e : RegularCutEdge v a S) (d : RegularCutEdge v b U) (f : RegularCutEdge v c J)
    (joined : (regularMidpointGraph v a S).Preconnected) (i j k l : Bool)
    {positive negative : BoundaryAtOne}
    (along : Shadows m (repr positive) (fun n => a ^ n))
    (against : Shadows m (repr negative) (fun n => a⁻¹ ^ n))
    (atP : positive ∈ regionIdealBoundary v m B[i] ∩ regionIdealBoundary v m C[j])
    (atM : negative ∈ regionIdealBoundary v m B[k] ∩ regionIdealBoundary v m C[l]) :
    ∃ L : Set Cover, IsCompact L ∧ X \ L ⊆ (B[i] ∩ C[j]) ∪ (B[k] ∩ C[l]) ∧
      ∀ E : Set Cover, IsCompact E →
        ((X ∩ (B[i] ∩ C[j])) \ E).Nonempty ∧ ((X ∩ (B[k] ∩ C[l])) \ E).Nonempty := by
  let L := (X ∩ Y) ∪ (X ∩ Z)
  have compact : IsCompact L :=
    (isCompact_regularCutGeodesicTraces_inter v a b trivialAB cutA cutB p q).union
      (isCompact_regularCutGeodesicTraces_inter v a c trivialAC cutA cutC p r)
  have apartB := disjoint_nearRegularTrace_of_trivial_common_period v m a b trivialAB cutA cutB e d p q
  have apartC := disjoint_nearRegularTrace_of_trivial_common_period v m a c trivialAC cutA cutC e f p r
  have places (s t : Bool) {w : BoundaryAtOne}
      (atW : w ∈ regionIdealBoundary v m B[s] ∩ regionIdealBoundary v m C[t]) (z : Cover)
      (near : NearTraceRegion v m (connectedComponentIn (X \ L) z) w) :
      connectedComponentIn (X \ L) z ⊆ B[s] ∩ C[t] := by
    have within := connectedComponentIn_subset (X \ L) z
    have follows : NearRegularTrace v a p m w := NearTraceRegion.mono v near (within.trans sdiff_subset)
    have outsideB : w ∉ limitSet m (letI := Geometry.Electric.Combing.toGroup G; Subgroup.zpowers b) :=
      fun h => Set.disjoint_left.mp apartB follows ((nearRegularTrace_iff_mem_cyclicLimitSet v b q m cutB d w).mpr h)
    have outsideC : w ∉ limitSet m (letI := Geometry.Electric.Combing.toGroup G; Subgroup.zpowers c) :=
      fun h => Set.disjoint_left.mp apartC follows ((nearRegularTrace_iff_mem_cyclicLimitSet v c r m cutC f w).mpr h)
    refine subset_inter
      (subset_side_of_preconnected_near_ideal_point v m b q ambient dim δ QB hyp convexB cutB d s outsideB atW.1
        isPreconnected_connectedComponentIn ?_ near)
      (subset_side_of_preconnected_near_ideal_point v m c r ambient dim δ QC hyp convexC cutC f t outsideC atW.2
        isPreconnected_connectedComponentIn ?_ near)
    · exact fun _ hz on => (within hz).2 (Or.inl ⟨(within hz).1, on⟩)
    · exact fun _ hz on => (within hz).2 (Or.inr ⟨(within hz).1, on⟩)
  obtain ⟨M, compactM, _, after⟩ := exists_compact_of_regular_trace_pole_regions v m a p δ hyp live cutA joined e
    compact along against (places i j atP) (places k l atM)
  refine ⟨M, compactM, after, fun E compactE => ?_⟩
  obtain ⟨xp, _, xm, _, nearP, nearM, _⟩ :=
    exists_regular_trace_tail_components_with_poles v a live p m δ hyp cutA joined e compact along against
  have points (s t : Bool) {w : BoundaryAtOne}
      (atW : w ∈ regionIdealBoundary v m B[s] ∩ regionIdealBoundary v m C[t]) (z : Cover)
      (near : NearTraceRegion v m (connectedComponentIn (X \ L) z) w) :
      ((X ∩ (B[s] ∩ C[t])) \ E).Nonempty := by
    by_contra none
    have within : connectedComponentIn (X \ L) z ⊆ E := by
      intro y hy
      by_contra outside
      exact none ⟨y, ⟨(connectedComponentIn_subset (X \ L) z hy).1, places s t atW z near hy⟩, outside⟩
    exact not_nearTraceRegion_of_subset_compact v m within compactE w near
  exact ⟨points i j atP xp nearP, points k l atM xm nearM⟩

local notation "As[" i "]" => cutGeodesicSide v 1 p i

set_option maxHeartbeats 1000000 in
/-- When the poles of a third shortest trace lie in opposite corners,
the two remaining corners are wholly on opposite ideal sides of it. -/
theorem opposite_ideal_corners_lie_in_opposite_third_sides [SimplyConnectedSpace (Presentation.RegularCover v)]
    (ambient : (D).Preconnected) (oneEnd : Subsingleton (D).end)
    (dim : ∀ F ∈ K.faces, F.card ≤ 3) (δ QA QB QC : ℕ) (hyp : Geometry.Rips.FourPoint (Geometry.wordDistance m) δ)
    (liveA : Function.Injective (fun n : ℤ => a ^ n)) (liveB : Function.Injective (fun n : ℤ => b ^ n))
    (liveC : Function.Injective (fun n : ℤ => c ^ n))
    (convexA : IsQuasiconvex m (letI := Geometry.Electric.Combing.toGroup G; Subgroup.zpowers a) QA)
    (convexB : IsQuasiconvex m (letI := Geometry.Electric.Combing.toGroup G; Subgroup.zpowers b) QB)
    (convexC : IsQuasiconvex m (letI := Geometry.Electric.Combing.toGroup G; Subgroup.zpowers c) QC)
    (trivialAB : ∀ i j : ℤ, a ^ i = b ^ j → a ^ i = 1)
    (trivialAC : ∀ i j : ℤ, a ^ i = c ^ j → a ^ i = 1)
    (trivialBC : ∀ i j : ℤ, b ^ i = c ^ j → b ^ i = 1)
    (cutA : FiniteCut (liftedGraph v a) S) (cutB : FiniteCut (liftedGraph v b) U) (cutC : FiniteCut (liftedGraph v c) J)
    (e : RegularCutEdge v a S) (d : RegularCutEdge v b U) (f : RegularCutEdge v c J)
    (joinA : (regularMidpointGraph v a S).Preconnected) (joinB : (regularMidpointGraph v b U).Preconnected)
    (joinC : (regularMidpointGraph v c J).Preconnected)
    (minA : LocallyShortestRegularCut v (regularCutSide v a S) p)
    (minB : LocallyShortestRegularCut v (regularCutSide v b U) q)
    (minC : LocallyShortestRegularCut v (regularCutSide v c J) r) (meet : (X ∩ Y).Nonempty)
    {aPlus aMinus cPlus cMinus : BoundaryAtOne}
    (aAlong : Shadows m (repr aPlus) (fun n => a ^ n))
    (aAgainst : Shadows m (repr aMinus) (fun n => a⁻¹ ^ n))
    (cAlong : Shadows m (repr cPlus) (fun n => c ^ n))
    (cAgainst : Shadows m (repr cMinus) (fun n => c⁻¹ ^ n)) (i j : Bool)
    (atP : cPlus ∈ regionIdealBoundary v m As[i] ∩ regionIdealBoundary v m B[!j])
    (atM : cMinus ∈ regionIdealBoundary v m As[!i] ∩ regionIdealBoundary v m B[j]) :
    ∃ k : Bool,
      regionIdealBoundary v m (As[i] ∩ B[j]) ⊆ regionIdealBoundary v m C[k] ∧
      regionIdealBoundary v m (As[!i] ∩ B[!j]) ⊆ regionIdealBoundary v m C[!k] := by
  have other_bool {s t : Bool} (different : s ≠ t) : t = !s := by cases s <;> cases t <;> simp_all
  have trivialCA (m n : ℤ) (equal : c ^ m = a ^ n) : c ^ m = 1 := equal.trans (trivialAC n m equal.symm)
  have trivialCB (m n : ℤ) (equal : c ^ m = b ^ n) : c ^ m = 1 := equal.trans (trivialBC n m equal.symm)
  obtain ⟨L, compactL, beyondC, _⟩ := exists_compact_of_regular_trace_in_ideal_corners v m c r a b p q
    ambient dim δ QA QB hyp liveC convexA convexB trivialCA trivialCB cutC cutA cutB f e d joinC i (!j) (!i) j
    cAlong cAgainst atP atM
  have meetCA := regular_traces_meet_of_poles_on_opposite_ideal_sides v m c r a p ambient dim δ QA hyp liveC
    convexA trivialCA cutC cutA f e joinC i (!i) (by cases i <;> decide) cAlong cAgainst atP.1 atM.1
  have meetAC : (X ∩ Z).Nonempty := inter_comm Z X ▸ meetCA
  obtain ⟨bp, bm, diffB, posB, negB⟩ := regular_poles_on_opposite_ideal_sides v m a p b q ambient oneEnd dim δ hyp
    liveA liveB trivialAB cutA cutB e d joinA joinB minA minB meet aAlong aAgainst
  obtain ⟨cp, cm, diffC, posC, negC⟩ := regular_poles_on_opposite_ideal_sides v m a p c r ambient oneEnd dim δ hyp
    liveA liveC trivialAC cutA cutC e f joinA joinC minA minC meetAC aAlong aAgainst
  rw [other_bool diffB] at negB
  rw [other_bool diffC] at negC
  obtain ⟨M, compactM, beyondA, farA⟩ := exists_compact_of_regular_trace_in_ideal_corners v m a p b c q r
    ambient dim δ QB QC hyp liveA convexB convexC trivialAB trivialAC cutA cutB cutC e d f joinA bp cp (!bp) (!cp)
    aAlong aAgainst ⟨posB, posC⟩ ⟨negB, negC⟩
  let side (s : Bool) := if s = bp then cp else !cp
  have opposite (s : Bool) : side (!s) = !(side s) := by cases s <;> cases bp <;> simp [side]
  have first (s : Bool) : (X ∩ B[s]) \ (L ∪ M) ⊆ C[side s] := by
    intro z hz
    have atA := beyondA ⟨hz.1.1, fun out => hz.2 (Or.inr out)⟩
    rcases eq_or_ne s bp with rfl | different
    · simp only [side, ite_eq_left rfl]
      rcases atA with pos | neg
      · exact pos.2
      · exact (Set.disjoint_left.mp (disjoint_opposite_geodesic_sides v q s) hz.1.2 neg.1).elim
    · have eq : s = !bp := other_bool different.symm
      subst s
      simp only [side, ite_eq_right different]
      rcases atA with pos | neg
      · exact (Set.disjoint_left.mp (disjoint_opposite_geodesic_sides v q bp) pos.1 hz.1.2).elim
      · exact neg.2
  have thirdP : (Z ∩ B[j]) \ (L ∪ M) ⊆ As[!i] := by
    intro z hz
    rcases beyondC ⟨hz.1.1, fun out => hz.2 (Or.inl out)⟩ with pos | neg
    · exact (Set.disjoint_left.mp (disjoint_opposite_geodesic_sides v q j) hz.1.2 pos.2).elim
    · exact neg.1
  have thirdM : (Z ∩ B[!j]) \ (L ∪ M) ⊆ As[!(!i)] := by
    intro z hz
    rcases beyondC ⟨hz.1.1, fun out => hz.2 (Or.inl out)⟩ with pos | neg
    · simpa only [Bool.not_not] using pos.1
    · exact (Set.disjoint_left.mp (disjoint_opposite_geodesic_sides v q j) neg.2 hz.1.2).elim
  have far (s : Bool) (E : Set Cover) (compact : IsCompact E) : ((X ∩ B[s]) \ E).Nonempty := by
    rcases eq_or_ne s bp with rfl | different
    · obtain ⟨z, hz⟩ := (farA E compact).1
      exact ⟨z, ⟨hz.1.1, hz.1.2.1⟩, hz.2⟩
    · rw [other_bool different.symm]
      obtain ⟨z, hz⟩ := (farA E compact).2
      exact ⟨z, ⟨hz.1.1, hz.1.2.1⟩, hz.2⟩
  have positive := regionIdealBoundary_corner_subset_of_trace_sides v m b q p r ambient oneEnd dim liveB cutB joinB d
    i j (side j) (compactL.union compactM) (first j) thirdP (far j)
  have negative := regionIdealBoundary_corner_subset_of_trace_sides v m b q p r ambient oneEnd dim liveB cutB joinB d
    (!i) (!j) (side (!j)) (compactL.union compactM) (first (!j)) thirdM (far (!j))
  rw [opposite j] at negative
  exact ⟨side j, positive, negative⟩

/-- Each corner containing one pole of the third trace subdivides into
two side intersections, and these meet in that pole alone. -/
theorem ideal_corners_subdivide_at_third_poles (ambient : (D).Preconnected)
    (dim : ∀ F ∈ K.faces, F.card ≤ 3) (δ QA QC : ℕ) (hyp : Geometry.Rips.FourPoint (Geometry.wordDistance m) δ)
    (liveC : Function.Injective (fun n : ℤ => c ^ n))
    (convexA : IsQuasiconvex m (letI := Geometry.Electric.Combing.toGroup G; Subgroup.zpowers a) QA)
    (convexC : IsQuasiconvex m (letI := Geometry.Electric.Combing.toGroup G; Subgroup.zpowers c) QC)
    (trivialAC : ∀ i j : ℤ, a ^ i = c ^ j → a ^ i = 1)
    (cutA : FiniteCut (liftedGraph v a) S) (cutC : FiniteCut (liftedGraph v c) J)
    (e : RegularCutEdge v a S) (f : RegularCutEdge v c J) {cPlus cMinus : BoundaryAtOne}
    (cAlong : Shadows m (repr cPlus) (fun n => c ^ n))
    (cAgainst : Shadows m (repr cMinus) (fun n => c⁻¹ ^ n)) (i j : Bool)
    (atP : cPlus ∈ regionIdealBoundary v m As[i] ∩ regionIdealBoundary v m B[!j])
    (atM : cMinus ∈ regionIdealBoundary v m As[!i] ∩ regionIdealBoundary v m B[j]) :
    let P := regionIdealBoundary v m As[i] ∩ regionIdealBoundary v m B[!j]
    let M := regionIdealBoundary v m As[!i] ∩ regionIdealBoundary v m B[j]
    let L := regionIdealBoundary v m C[false]
    let R := regionIdealBoundary v m C[true]
    ((P ∩ L) ∪ (P ∩ R) = P ∧ (P ∩ L) ∩ (P ∩ R) = {cPlus}) ∧
      ((M ∩ L) ∪ (M ∩ R) = M ∧ (M ∩ L) ∩ (M ∩ R) = {cMinus}) := by
  let H := limitSet m (letI := Geometry.Electric.Combing.toGroup G; Subgroup.zpowers c)
  have along : Shadows m (repr cPlus) (letI := Geometry.Electric.Combing.toGroup G; fun n : ℕ => c ^ n) := by
    rwa [metricGroup_npowers]
  have against : Shadows m (repr cMinus) (letI := Geometry.Electric.Combing.toGroup G; fun n : ℕ => c⁻¹ ^ n) := by
    rwa [metricGroup_npowers]
  have endpoints : H = {cPlus, cMinus} :=
    limitSet_zpowers_eq_of_signed_shadows m δ hyp c (metricGroup_injective_zpowers liveC) along against
  have cSides := regular_side_ideal_boundaries v m c r ambient dim δ QC hyp convexC cutC f
  have aSides := regular_side_ideal_boundaries v m a p ambient dim δ QA hyp convexA cutA e
  have apart := disjoint_nearRegularTrace_of_trivial_common_period v m a c trivialAC cutA cutC e f p r
  have exclude {x : BoundaryAtOne} (pole : x ∈ H) {s t : Bool} (different : s ≠ t)
      (here : x ∈ regionIdealBoundary v m As[s]) (there : x ∈ regionIdealBoundary v m As[t]) : False := by
    have both : x ∈ regionIdealBoundary v m As[false] ∩ regionIdealBoundary v m As[true] := by
      cases s <;> cases t
      · exact (different rfl).elim
      · exact ⟨here, there⟩
      · exact ⟨there, here⟩
      · exact (different rfl).elim
    have nearA := (nearRegularTrace_iff_mem_cyclicLimitSet v a p m cutA e x).mpr (aSides.2.2.2 ▸ both)
    have nearC := (nearRegularTrace_iff_mem_cyclicLimitSet v c r m cutC f x).mpr pole
    exact Set.disjoint_left.mp apart nearA nearC
  have different : i ≠ !i := by cases i <;> decide
  have plus : cPlus ∈ H := endpoints.symm ▸ mem_insert cPlus _
  have minus : cMinus ∈ H := endpoints.symm ▸ mem_insert_of_mem _ (mem_singleton _)
  have split (W : Set BoundaryAtOne) {x y : BoundaryAtOne} (order : H = {x, y}) (inside : x ∈ W) (outside : y ∉ W) :
      (W ∩ regionIdealBoundary v m C[false]) ∪ (W ∩ regionIdealBoundary v m C[true]) = W ∧
        (W ∩ regionIdealBoundary v m C[false]) ∩ (W ∩ regionIdealBoundary v m C[true]) = {x} := by
    constructor
    · rw [← inter_union_distrib_left, cSides.2.2.1, inter_univ]
    · rw [inter_inter_inter_comm, inter_self, cSides.2.2.2]
      change W ∩ H = {x}
      rw [order]
      ext u
      simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff]
      exact ⟨fun ⟨atW, hu⟩ => hu.resolve_right (fun eq => outside (eq ▸ atW)), fun eq => ⟨eq.symm ▸ inside, Or.inl eq⟩⟩
  dsimp only
  refine ⟨split _ endpoints atP (fun inW => exclude minus different.symm atM.1 inW.1), ?_⟩
  exact split _ (endpoints.trans (by rw [Set.pair_comm])) atM (fun inW => exclude plus different atP.1 inW.1)

end PrescribedCorners

end

end WellNestedWordProblem.AnnulusSplitting.Tracks

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.regionIdealBoundary_sdiff_compact
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.preconnected_avoids_geodesic_corner_of_trace_sides
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.exists_compact_of_regular_trace_pole_regions
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.regionIdealBoundary_corner_subset_of_trace_sides
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.exists_compact_of_regular_trace_in_ideal_corners
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.regular_traces_meet_of_poles_on_opposite_ideal_sides
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.opposite_ideal_corners_lie_in_opposite_third_sides
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.ideal_corners_subdivide_at_third_poles
