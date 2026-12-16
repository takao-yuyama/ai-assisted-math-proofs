import WellNestedWordProblem.AnnulusSplitting.TraceTails
import WellNestedWordProblem.AnnulusSplitting.TracePoles

/-! The two signs of the integer coordinates on a periodic track
correspond to the poles of its cyclic subgroup. -/

namespace WellNestedWordProblem.Geometry.RayBoundary

open MullerSchupp.CenterGeometry (Marking)
open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.Geometry.TriangleCore

attribute [local instance] Electric.Combing.toGroup

variable {G T : Type} [GroupLaw G] {ev : T → G}

/-- If positive powers stay near a ray, all points of that ray stay
within bounded distance of powers beyond any prescribed exponent. -/
theorem near_large_powers_of_shadow (m : Marking ev) (r : Ray (wordDistance m) (1 : G))
    {g : G} (live : Function.Injective (fun z : ℤ => g^z))
    (shadow : Shadows m r (fun n => g^n)) (N : ℕ) :
    ∃ B : ℕ, ∀ t : ℕ, ∃ n : ℕ, N ≤ n ∧ (wordDistance m).d (r.pt t) (g^n) ≤ B := by
  let O := wordDistance m
  let L := powerLength m g
  obtain ⟨B,near⟩ := shadow_at_radius m r _ shadow
  refine ⟨B+L N+L 1,fun t => ?_⟩
  obtain ⟨K,far⟩ := powers_diverge m live t
  have reaches : ∃ k : ℕ, t ≤ L (N+k) := ⟨K,far _ (by omega)⟩
  let k := Nat.find reaches
  have high : t ≤ L (N+k) := Nat.find_spec reaches
  have gap : L (N+k) - t ≤ L N + L 1 := by
    cases hk : k with
    | zero =>
      rw [Nat.add_zero]
      exact (Nat.sub_le ..).trans (Nat.le_add_right ..)
    | succ j =>
      have low : ¬ t ≤ L (N+j) := Nat.find_min reaches (show j < k by omega)
      have step : L (N+j+1) ≤ L (N+j)+L 1 := power_subadd m g (N+j) 1
      rw [←Nat.add_assoc]
      omega
  have across : O.d (r.pt t) (r.pt (L (N+k))) = L (N+k)-t := r.iso _ _ high
  have close : O.d (r.pt (L (N+k))) (g^(N+k)) ≤ B := near _
  refine ⟨N+k,by omega,?_⟩
  change O.d (r.pt t) (g^(N+k)) ≤ _
  apply (O.triangle (r.pt t) (r.pt (L (N+k))) (g^(N+k))).trans
  rw [across]
  omega

end WellNestedWordProblem.Geometry.RayBoundary

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.RayBoundary

noncomputable section

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusTraceTailPoles {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G T : Type} [Fintype V] [DecidableEq V] [Group G] {ev : T → G}
variable {K : AbstractSimplicialComplex V} (v : Voltage K G)
variable (a : G) {S : Set (V × Geometry.Schreier.Vertex a)}

/-- A ray follows a subset of the regular cover when every vertex of the
ray has bounded distance from the label of an active vertex of that subset. -/
def NearTraceRegion (m : Marking ev) (W : Set (CosetCover v (1 : G)))
    (x : Boundary (Geometry.wordDistance m) (1 : G)) : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, ∃ z ∈ W, ∃ u : V × Geometry.Schreier.Vertex (1 : G),
    activeVertex v 1 z u ∧ (Geometry.wordDistance m).d ((repr x).pt n) u.2.out ≤ B

theorem NearTraceRegion.mono {m : Marking ev} {W W' : Set (CosetCover v (1 : G))}
    {x : Boundary (Geometry.wordDistance m) (1 : G)} (h : NearTraceRegion v m W x) (subset : W ⊆ W') :
    NearTraceRegion v m W' x := by
  obtain ⟨B,near⟩ := h
  refine ⟨B,fun n => ?_⟩
  obtain ⟨z,hz,u,active,close⟩ := near n
  exact ⟨z,subset hz,u,active,close⟩

theorem exists_label_radius_of_compact (m : Marking ev)
    {L : Set (CosetCover v (1 : G))} (compact : IsCompact L) :
    ∃ B : ℕ, ∀ z ∈ L, ∀ u, activeVertex v 1 z u → (Geometry.wordDistance m).d 1 u.2.out ≤ B := by
  let O := Geometry.wordDistance m
  let _ := graphLocallyFinite v (1 : G)
  obtain ⟨F,cover⟩ := finite_active_vertices v 1 compact
  let H := (closedNeighborhood (liftedGraph v (1 : G)) (F : Set (V × Geometry.Schreier.Vertex (1 : G))))
  have finite : H.Finite := closedNeighborhood_finite F.finite_toSet
  let B := finite.toFinset.sup (fun u => O.d 1 u.2.out)
  refine ⟨B,fun z hz u active => ?_⟩
  obtain ⟨w,hw,atW⟩ := cover z hz
  have inH : u ∈ H := by
    by_cases same : w.1 = u.1
    · rw [←activeVertex_injective v 1 atW active same]
      exact mem_closedNeighborhood_of_mem hw
    · exact mem_closedNeighborhood_of_adj hw (activeVertex_adj v 1 atW active same)
  exact Finset.le_sup (f := fun w : V × Geometry.Schreier.Vertex (1 : G) => O.d 1 w.2.out)
    (finite.mem_toFinset.mpr inH)

theorem not_nearTraceRegion_of_subset_compact (m : Marking ev)
    {W L : Set (CosetCover v (1 : G))} (subset : W ⊆ L) (compact : IsCompact L)
    (x : Boundary (Geometry.wordDistance m) (1 : G)) : ¬ NearTraceRegion v m W x := by
  let O := Geometry.wordDistance m
  obtain ⟨B,labels⟩ := exists_label_radius_of_compact v m compact
  rintro ⟨C,near⟩
  let n := B+C+1
  obtain ⟨z,hz,u,active,close⟩ := near n
  have bound : O.d 1 u.2.out ≤ B := labels z (subset hz) u active
  have total := O.triangle 1 u.2.out ((repr x).pt n)
  rw [(repr x).rad,O.symm u.2.out ((repr x).pt n)] at total
  change O.d ((repr x).pt n) u.2.out ≤ C at close
  dsimp only [n] at total close
  omega

variable (live : Function.Injective (fun z : ℤ => a^z)) (p : RegularCutEdge v a S → EdgePosition)

local notation "A" => regularCutSide v a S
local notation "s" => cutNormalType v (1 : G) A
local notation "P" => projectivePositions (fun e => cutCoordinate v (1 : G) e (p e))
local notation "Z" => cutGeodesicTrace v (1 : G) p
local notation "coord" => regularCutEdgeIntegerEquiv v a (S := S) live

omit [Fintype V] [DecidableEq V] in
private theorem dist_power_translated_vertex (m : Marking ev) (n : ℤ) (u : V × Geometry.Schreier.Vertex (1 : G)) :
    (Geometry.wordDistance m).d (a^n) (translateVertex (a^n) u).2.out = (Geometry.wordDistance m).d 1 u.2.out := by
  rw [translated_vertex_out]
  have eq := MullerSchupp.CenterGeometry.dist_translate m.norm (a^n) 1 u.2.out
  change (Geometry.wordDistance m).d (a^n * 1) (a^n * u.2.out) = (Geometry.wordDistance m).d 1 u.2.out at eq
  simpa only [mul_one] using eq

omit [Fintype V] in
theorem dist_power_regularCutEdgeIntegerEquiv_start (m : Marking ev)
    (n : ℤ) (q : CutEdge v a S) :
    (Geometry.wordDistance m).d (a^n) (coord (n,q)).val.1.2.out =
      (Geometry.wordDistance m).d 1 (coord (0,q)).val.1.2.out := by
  have shifted : coord (n,q) = translateRegularMidpointGraph v a S n (coord (0,q)) := by
    simpa only [add_zero] using regularCutEdgeIntegerEquiv_shift v a live n (0,q)
  rw [shifted]
  exact dist_power_translated_vertex a m n (coord (0,q)).val.1

/-- Active vertices sharing a point with a positioned crossed edge's
inside endpoint remain uniformly close to the same power. -/
theorem exists_label_distance_to_coordinate_power (m : Marking ev)
    (cut : FiniteCut (liftedGraph v a) S) :
    ∃ B : ℕ, ∀ (n : ℤ) (q : CutEdge v a S) (y : CosetCover v (1 : G)) u,
      activeVertex v 1 y (coord (n,q)).val.1 → activeVertex v 1 y u →
        (Geometry.wordDistance m).d (a^n) u.2.out ≤ B := by
  let O := Geometry.wordDistance m
  let D := liftedGraph v (1 : G)
  let _ := graphLocallyFinite v (1 : G)
  let _ : Finite (CutEdge v a S) := cut.finite_crossingEdges.to_subtype
  let initial (q : CutEdge v a S) := (coord (0,q)).val.1
  let H := closedNeighborhood D (range initial)
  have finite : H.Finite := closedNeighborhood_finite (finite_range initial)
  let B := finite.toFinset.sup (fun u => O.d 1 u.2.out)
  refine ⟨B,fun n q y u start endpoint => ?_⟩
  let moved := (coord (n,q)).val.1
  have shifted : moved = translateVertex (a^n) (initial q) := by
    exact congrArg (fun e : RegularCutEdge v a S => e.val.1)
      (show coord (n,q) = translateRegularMidpointGraph v a S n (coord (0,q)) by
        simpa only [add_zero] using regularCutEdgeIntegerEquiv_shift v a live n (0,q))
  let w := translateVertex (a^n)⁻¹ u
  have back : translateVertex (a^n) w = u := by
    dsimp only [w]
    rw [←translateVertex_mul,mul_inv_cancel,translateVertex_one]
  have startBack : translateVertex (a^n)⁻¹ moved = initial q := by
    rw [shifted,←translateVertex_mul,inv_mul_cancel,translateVertex_one]
  have inH : w ∈ H := by
    have base : initial q ∈ range initial := mem_range_self q
    by_cases same : moved.1 = u.1
    · have equal : moved = u := activeVertex_injective v 1 start endpoint same
      change translateVertex (a^n)⁻¹ u ∈ H
      rw [←equal,startBack]
      exact mem_closedNeighborhood_of_mem base
    · have step := translateVertex_adj (a^n)⁻¹ (activeVertex_adj v 1 start endpoint same)
      rw [startBack] at step
      exact mem_closedNeighborhood_of_adj base step
  rw [←back,dist_power_translated_vertex]
  exact Finset.le_sup (f := fun w : V × Geometry.Schreier.Vertex (1 : G) => O.d 1 w.2.out)
    (finite.mem_toFinset.mpr inH)

/-- Natural powers agree in the cover group and the word metric group. -/
theorem metricGroup_npowers (c : G) :
    (letI := Geometry.Electric.Combing.toGroup G; fun n : ℕ => c^n) = (fun n : ℕ => c^n) :=
  congrArg (fun inst : Group G => letI := inst; fun n : ℕ => c^n)
    (show Geometry.Electric.Combing.toGroup G = (inferInstance : Group G) from Group.ext rfl)

/-- Transfer the infinite order of an element to the word metric group. -/
theorem metricGroup_injective_zpowers {c : G}
    (injective : Function.Injective (fun z : ℤ => c^z)) :
    (letI := Geometry.Electric.Combing.toGroup G; Function.Injective (fun z : ℤ => c^z)) :=
  (congrArg (fun inst : Group G => letI := inst; Function.Injective (fun z : ℤ => c^z))
    (show Geometry.Electric.Combing.toGroup G = (inferInstance : Group G) from Group.ext rfl)).mpr injective

private theorem nearTraceRegion_of_coordinate_sequence (m : Marking ev)
    (q : CutEdge v a S) {c : G} (cyclic : Function.Injective (fun z : ℤ => c^z))
    {x : Boundary (Geometry.wordDistance m) (1 : G)} (shadow : Shadows m (repr x) (fun n => c^n))
    {W : Set (CosetCover v (1 : G))} (height : ℕ → ℤ) (N : ℕ)
    (power : ∀ n : ℕ, c^n = a^(height n))
    (present : ∀ n : ℕ, N ≤ n → (s).realizeVertex P (coord (height n,q)) ∈ W) :
    NearTraceRegion v m W x := by
  let O := Geometry.wordDistance m
  have shadow' : Shadows m (repr x) (letI := Geometry.Electric.Combing.toGroup G; fun n : ℕ => c^n) := by
    rwa [metricGroup_npowers]
  obtain ⟨B,near⟩ := near_large_powers_of_shadow m (repr x) (metricGroup_injective_zpowers cyclic) shadow' N
  have near' : ∀ i : ℕ, ∃ n : ℕ, N ≤ n ∧ O.d ((repr x).pt i) (c^n) ≤ B := by
    change (fun f : ℕ → G => ∀ i : ℕ, ∃ n : ℕ, N ≤ n ∧ O.d ((repr x).pt i) (f n) ≤ B)
      (letI := Geometry.Electric.Combing.toGroup G; fun n : ℕ => c^n) at near
    rwa [metricGroup_npowers] at near
  refine ⟨B+O.d 1 (coord (0,q)).val.1.2.out,fun i => ?_⟩
  obtain ⟨n,late,close⟩ := near' i
  let e := coord (height n,q)
  let u := e.val.1
  have active := realizedVertex_active v 1 p (cutEdgeEnds v 1 A e).1
  have offset := dist_power_regularCutEdgeIntegerEquiv_start v a live m (height n) q
  exact ⟨(s).realizeVertex P e,present n late,u,active,
    (O.triangle _ (a^(height n)) _).trans (Nat.add_le_add ((power n) ▸ close) offset.le)⟩

private theorem eq_of_nearTraceRegion_of_signed_powers (m : Marking ev) (δ : ℕ)
    (hyperbolic : Geometry.Rips.FourPoint (Geometry.wordDistance m) δ) {U L : Set (CosetCover v (1 : G))}
    (compact : IsCompact L) {c : G} {x pole : Boundary (Geometry.wordDistance m) (1 : G)}
    (shadow : Shadows m (repr pole) (fun n => c^n))
    (closeToPowers : ∃ E : ℕ, ∀ y ∈ U, y ∉ L → ∀ u, activeVertex v 1 y u →
      ∃ k : ℕ, (Geometry.wordDistance m).d (c^k) u.2.out ≤ E)
    (near : NearTraceRegion v m U x) : x = pole := by
  let O := Geometry.wordDistance m
  obtain ⟨F,labels⟩ := exists_label_radius_of_compact v m compact
  obtain ⟨B,near⟩ := near
  obtain ⟨E,nearPowers⟩ := closeToPowers
  obtain ⟨D,along⟩ := shadow
  have far : ∀ N : ℕ, ∃ i j, N ≤ i ∧ N ≤ j ∧ O.d ((repr x).pt i) ((repr pole).pt j) ≤ B+E+D := by
    intro N
    let i := N+B+E+D+F+1
    obtain ⟨y,hy,u,active,hit⟩ := near i
    have outside : y ∉ L := by
      intro inside
      have length := O.triangle 1 u.2.out ((repr x).pt i)
      rw [(repr x).rad,O.symm u.2.out ((repr x).pt i)] at length
      have bounded : O.d 1 u.2.out ≤ F := labels y inside u active
      change O.d ((repr x).pt i) u.2.out ≤ B at hit
      dsimp only [i] at length hit
      omega
    obtain ⟨k,estimate⟩ := nearPowers y hy outside u active
    obtain ⟨j,toward⟩ := along k
    have hitPower : O.d ((repr x).pt i) (c^k) ≤ B+E :=
      (O.triangle _ u.2.out _).trans (Nat.add_le_add hit ((O.symm _ _).trans_le estimate))
    have compare : O.d ((repr x).pt i) ((repr pole).pt j) ≤ B+E+D :=
      (O.triangle _ (c^k) _).trans (Nat.add_le_add hitPower ((O.symm _ _).trans_le toward))
    have radii := O.triangle 1 ((repr pole).pt j) ((repr x).pt i)
    rw [(repr x).rad,(repr pole).rad,O.symm ((repr pole).pt j) ((repr x).pt i)] at radii
    exact ⟨i,j,by dsimp [i]; omega,by dsimp only [i] at radii compare; omega,compare⟩
  have same : Same (repr x) (repr pole) :=
    ⟨2*δ,same_of_arbitrarily_close δ hyperbolic (repr x) (repr pole) (B+E+D) far⟩
  have identified : point (repr x) = point (repr pole) := Quotient.sound same
  exact (point_repr x).symm.trans (identified.trans (point_repr pole))

include live in
/-- The components carrying the positive and negative tails follow the
corresponding poles. A component has noncompact closure exactly when it
can be followed by a pole. If the two components are distinct, each has
only the pole for its sign. -/
theorem exists_regular_trace_tail_components_with_poles (m : Marking ev) (δ : ℕ)
    (hyperbolic : Geometry.Rips.FourPoint (Geometry.wordDistance m) δ)
    (cut : FiniteCut (liftedGraph v a) S) (connected : (regularMidpointGraph v a S).Preconnected)
    (e : RegularCutEdge v a S) {C : Set (CosetCover v (1 : G))} (compact : IsCompact C)
    {positive negative : Boundary (Geometry.wordDistance m) (1 : G)}
    (along : Shadows m (repr positive) (fun n => a^n))
    (against : Shadows m (repr negative) (fun n => a⁻¹^n)) :
    let W := Z \ C
    ∃ xp ∈ W, ∃ xm ∈ W,
      NearTraceRegion v m (connectedComponentIn W xp) positive ∧
      NearTraceRegion v m (connectedComponentIn W xm) negative ∧
      (connectedComponentIn W xp ≠ connectedComponentIn W xm →
        (∀ y, NearTraceRegion v m (connectedComponentIn W xp) y ↔ y = positive) ∧
        (∀ y, NearTraceRegion v m (connectedComponentIn W xm) y ↔ y = negative)) ∧
      (∀ x, ¬ IsCompact (closure (connectedComponentIn W x)) →
        connectedComponentIn W x = connectedComponentIn W xp ∨
          connectedComponentIn W x = connectedComponentIn W xm) ∧
      ∀ x : CosetCover v (1 : G),
        ((¬ IsCompact (closure (connectedComponentIn W x))) ↔
          NearTraceRegion v m (connectedComponentIn W x) positive ∨
          NearTraceRegion v m (connectedComponentIn W x) negative) ∧
        ∀ y, NearTraceRegion v m (connectedComponentIn W x) y → y = positive ∨ y = negative := by
  let W := Z \ C
  obtain ⟨R,nonnegative,xp,posMem,xm,negMem,posTail,negTail,_,_,classify,L,compactL,outside⟩ :=
    exists_regular_trace_tail_components v a live p cut connected e compact
  let q := projectRegularCutEdge v a e
  have posNear : NearTraceRegion v m (connectedComponentIn W xp) positive :=
    nearTraceRegion_of_coordinate_sequence v a live p m q live along (fun n => n) R.toNat
      (by intro n; simp) (fun n late => posTail n (by omega) q)
  have liveInv : Function.Injective (fun z : ℤ => a⁻¹^z) := by
    intro i j equal
    exact live (by simpa using equal)
  have negNear : NearTraceRegion v m (connectedComponentIn W xm) negative :=
    nearTraceRegion_of_coordinate_sequence v a live p m q liveInv against (fun n => -(n : ℤ)) R.toNat
      (by intro n; simp [zpow_neg,inv_pow]) (fun n late => negTail (-(n : ℤ)) (by omega) q)
  refine ⟨xp,posMem,xm,negMem,posNear,negNear,?_,classify,fun x => ⟨⟨?_,?_⟩,?_⟩⟩
  · intro distinct
    obtain ⟨E,estimate⟩ := exists_label_distance_to_coordinate_power v a live m cut
    refine ⟨fun y => ⟨?_,fun equal => equal ▸ posNear⟩,fun y => ⟨?_,fun equal => equal ▸ negNear⟩⟩
    · apply eq_of_nearTraceRegion_of_signed_powers v m δ hyperbolic compactL along
      refine ⟨E,fun z hz notNear u active => ?_⟩
      obtain ⟨⟨n,d⟩,source,sign | sign⟩ := outside z (connectedComponentIn_subset W xp hz) notNear
      · have exponent : 0 ≤ n := nonnegative.trans sign.1
        refine ⟨n.toNat,?_⟩
        rw [←zpow_natCast,Int.toNat_of_nonneg exponent]
        exact estimate n d z u source active
      · exact (distinct ((connectedComponentIn_eq hz).trans (connectedComponentIn_eq sign.2).symm)).elim
    · apply eq_of_nearTraceRegion_of_signed_powers v m δ hyperbolic compactL against
      refine ⟨E,fun z hz notNear u active => ?_⟩
      obtain ⟨⟨n,d⟩,source,sign | sign⟩ := outside z (connectedComponentIn_subset W xm hz) notNear
      · exact (distinct ((connectedComponentIn_eq sign.2).trans (connectedComponentIn_eq hz).symm)).elim
      · have exponent : 0 ≤ -n := by have := sign.1; dsimp at this; omega
        refine ⟨(-n).toNat,?_⟩
        rw [inv_pow,←zpow_natCast,←zpow_neg,Int.toNat_of_nonneg exponent,neg_neg]
        exact estimate n d z u source active
  · intro noncompact
    rcases classify x noncompact with pos | neg
    · exact Or.inl (pos ▸ posNear)
    · exact Or.inr (neg ▸ negNear)
  · intro near compactClosure
    exact near.elim (not_nearTraceRegion_of_subset_compact v m subset_closure compactClosure _)
      (not_nearTraceRegion_of_subset_compact v m subset_closure compactClosure _)
  · intro y near
    have broad : NearRegularTrace v a p m y := NearTraceRegion.mono v near
      ((connectedComponentIn_subset W x).trans sdiff_subset)
    have membership := (nearRegularTrace_iff_mem_cyclicLimitSet v a p m cut e y).mp broad
    have along' : Shadows m (repr positive) (letI := Geometry.Electric.Combing.toGroup G; fun n : ℕ => a^n) := by
      rwa [metricGroup_npowers]
    have against' : Shadows m (repr negative) (letI := Geometry.Electric.Combing.toGroup G; fun n : ℕ => a⁻¹^n) := by
      rwa [metricGroup_npowers]
    rw [limitSet_zpowers_eq_of_signed_shadows m δ hyperbolic a
      (metricGroup_injective_zpowers live) along' against'] at membership
    simpa only [mem_insert_iff,mem_singleton_iff] using membership

end

end WellNestedWordProblem.AnnulusSplitting.Tracks

#print axioms WellNestedWordProblem.Geometry.RayBoundary.near_large_powers_of_shadow
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.exists_regular_trace_tail_components_with_poles
