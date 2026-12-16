import WellNestedWordProblem.AnnulusSplitting.NestedGeometricSides
import WellNestedWordProblem.AnnulusSplitting.CornerCandidates

/-! Signed geometric sides follow deck translations of the positioned
trace and its vertex shore. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron
open WellNestedWordProblem.AnnulusSplitting.Presentation
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.RayBoundary

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology deckAction
local instance instDiscreteTopologyVertex_wNAnnulusGeometricSideOrbit {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G : Type} [Fintype V] [DecidableEq V] [Group G]
variable {K : AbstractSimplicialComplex V} {v : Voltage K G}

local notation "Vertex" => (V × Geometry.Schreier.Vertex (1 : G))
local notation "Cover" => CosetCover v (1 : G)

/-- Left multiplication on the sheets of the regular cover is continuous. -/
theorem continuous_mapTotalSheet_deck (g : G) :
    Continuous (v.mapTotalSheet (translateIdentity g) : Cover → Cover) := by
  let q := regularToCoset v (1 : G)
  apply (regularToCoset_isQuotientCoveringMap v (1 : G)).toIsQuotientMap.continuous_iff.mpr
  have eq : v.mapTotalSheet (translateIdentity g) ∘ q = q ∘ (g • ·) :=
    funext fun z => (regularToCoset_deck_mapTotalSheet v g z).symm
  rw [eq]
  exact (regularToCoset_isQuotientCoveringMap v (1 : G)).continuous.comp
    ((regularProjection_isQuotientCoveringMap v).continuous_const_smul g)

set_option maxHeartbeats 900000 in
/-- Once the trace and the vertex shore agree under a deck map, the
open geometric sides agree under the same map. -/
theorem LocallyShortestAxis.side_eq_deck_preimage {a b : G} (A : LocallyShortestAxis v a)
    (B : LocallyShortestAxis v b) (g : G) (ambient : (liftedGraph v (1 : G)).Preconnected)
    (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    (trace : B.trace = v.mapTotalSheet (translateIdentity g) ⁻¹' A.trace)
    (shore : regularCutSide v b B.shore = translateVertex g ⁻¹' regularCutSide v a A.shore)
    (i : Bool) : B.side i = v.mapTotalSheet (translateIdentity g) ⁻¹' A.side i := by
  let move := v.mapTotalSheet (translateIdentity g)
  have apart (s : Bool) : Disjoint (A.side s) (A.side (!s)) := by
    cases s
    · exact (disjoint_cutGeodesicSides v 1 A.positions).symm
    · exact disjoint_cutGeodesicSides v 1 A.positions
  have anySide (s : Bool) : B.side s ⊆ move ⁻¹' A.side s := by
    have outside : move '' B.side s ⊆ A.traceᶜ := by
      rintro _ ⟨x, hx, rfl⟩ hit
      apply cutGeodesicSide_subset_compl v 1 B.positions s hx
      change x ∈ B.trace
      rw [trace]
      exact hit
    obtain ⟨t, into⟩ := exists_cutGeodesicSide_of_preconnected v 1 A.positions dim
      ((B.pathConnected_side ambient s).isConnected.2.image _ (continuous_mapTotalSheet_deck g).continuousOn)
      outside
    have same : t = s := by
      by_contra different
      have opposite : t = !s := by cases t <;> cases s <;> simp_all
      obtain ⟨x, hx⟩ : (B.vertexSide s).Nonempty := by
        cases s
        · exact ⟨B.edge.val.2, B.edge.property.2.2⟩
        · exact ⟨B.edge.val.1, B.edge.property.2.1⟩
      have vertex : translateVertex g x ∈ A.vertexSide s := by
        change x ∈ cutVertexSide 1 (regularCutSide v b B.shore) s at hx
        rw [shore] at hx
        cases s <;> exact hx
      have lower := (vertex_mem_cutGeodesicSide_iff v 1 B.positions s x).mpr hx
      have upper := (vertex_mem_cutGeodesicSide_iff v 1 A.positions s (translateVertex g x)).mpr vertex
      have image : move ((fiberAtVertex v 1 x.1 x.2).val) =
          (fiberAtVertex v 1 (translateVertex g x).1 (translateVertex g x).2).val := rfl
      have upper' : move ((fiberAtVertex v 1 x.1 x.2).val) ∈ A.side s := image.symm ▸ upper
      exact Set.disjoint_left.mp (apart s) upper' (opposite ▸ into ⟨_, lower, rfl⟩)
    intro x hx
    exact same ▸ into ⟨x, hx, rfl⟩
  refine (anySide i).antisymm ?_
  intro x hx
  by_contra miss
  have off : x ∈ (B.side i)ᶜ := miss
  rw [compl_cutGeodesicSide_eq_trace_union B.positions dim i] at off
  rcases off with hit | other
  · apply cutGeodesicSide_subset_compl v 1 A.positions i hx
    change x ∈ v.mapTotalSheet (translateIdentity g) ⁻¹' A.trace
    rwa [← trace]
  · exact Set.disjoint_left.mp (apart i) hx (anySide (!i) other)

set_option maxHeartbeats 900000 in
/-- The positive-power translates of an entire active vertex star
eventually lie on the side of the attracting pole. -/
theorem LocallyShortestAxis.eventually_activeStar_side_of_shadowed_powers {T : Type} {ev : T → G}
    {m : Marking ev} {a g : G} (A : LocallyShortestAxis v a) (P : AxisPoles m a)
    (ambient : (liftedGraph v (1 : G)).Preconnected) (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    (δ : ℕ) (hyp : Geometry.Rips.FourPoint (Geometry.wordDistance m) δ)
    (live : Function.Injective (fun n : ℤ => g ^ n)) {p : Boundary (Geometry.wordDistance m) (1 : G)}
    (along : Shadows m (repr p) (fun n : ℕ => g ^ n)) (off : p ∉ P.points)
    (i : Bool) (side : p ∈ A.idealSide m i) (x : Vertex) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ z : Cover, activeVertex v 1 z x →
      v.mapTotalSheet (translateIdentity (g ^ n)) z ∈ A.side i := by
  obtain ⟨L, adjacent⟩ := exists_adjacent_label_bound v m
  obtain ⟨M, opposite⟩ := exists_same_side_vertex_near_active_label v m A.positions dim (!i)
  let R := (Geometry.wordDistance m).d 1 x.2.out + (L + M)
  obtain ⟨N, within⟩ := A.eventually_vertexSide_of_shadowed_powers P ambient dim δ hyp live along off i side R
  refine ⟨N, fun n hn z active => ?_⟩
  let w := v.mapTotalSheet (translateIdentity (g ^ n)) z
  let u := translateVertex (g ^ n) x
  have uActive : activeVertex v 1 w u := (activeVertex_map_deck_iff v (g ^ n) z x).mpr active
  have distance : (Geometry.wordDistance m).d (g ^ n) u.2.out = (Geometry.wordDistance m).d 1 x.2.out := by
    change (Geometry.wordDistance m).d (g ^ n) (translateVertex (g ^ n) x).2.out = _
    rw [translated_vertex_out]
    have invariant := MullerSchupp.CenterGeometry.dist_translate m.norm (g ^ n) 1 x.2.out
    change (Geometry.wordDistance m).d ((g ^ n) * 1) ((g ^ n) * x.2.out) = (Geometry.wordDistance m).d 1 x.2.out at invariant
    rwa [mul_one] at invariant
  have close (y : Vertex) (hy : (Geometry.wordDistance m).d u.2.out y.2.out ≤ L + M) : y ∈ A.vertexSide i :=
    within n hn y (((Geometry.wordDistance m).triangle _ u.2.out _).trans (Nat.add_le_add distance.le hy))
  have missTrace : w ∉ A.trace := by
    intro hit
    obtain ⟨y, adj, separates⟩ :=
      activeVertex_mem_frontier_of_mem_cutGeodesicTrace v 1 A.positions hit uActive
    have uSide := close u ((Geometry.wordDistance m).refl _ ▸ Nat.zero_le (L + M))
    have ySide := close y ((adjacent adj).trans (Nat.le_add_right L M))
    cases i
    · exact separates (iff_of_false uSide ySide)
    · exact separates (iff_of_true uSide ySide)
  have missOpposite : w ∉ A.side (!i) := by
    intro hit
    obtain ⟨y, hy, near⟩ := opposite hit uActive
    change y ∈ A.vertexSide (!i) at hy
    rw [A.vertexSide_not] at hy
    exact hy (close y (near.trans (Nat.le_add_left M L)))
  by_contra missed
  have cover : w ∈ (A.side i)ᶜ := missed
  rw [compl_cutGeodesicSide_eq_trace_union A.positions dim i] at cover
  exact cover.elim missTrace missOpposite

/-- A point moved by positive powers eventually reaches the open side
of the attracting pole, provided the pole is not a pole of the axis. -/
theorem LocallyShortestAxis.eventually_side_of_shadowed_powers {T : Type} {ev : T → G}
    {m : Marking ev} {a g : G} (A : LocallyShortestAxis v a) (P : AxisPoles m a)
    (ambient : (liftedGraph v (1 : G)).Preconnected) (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    (δ : ℕ) (hyp : Geometry.Rips.FourPoint (Geometry.wordDistance m) δ)
    (live : Function.Injective (fun n : ℤ => g ^ n)) {p : Boundary (Geometry.wordDistance m) (1 : G)}
    (along : Shadows m (repr p) (fun n : ℕ => g ^ n)) (off : p ∉ P.points)
    (i : Bool) (side : p ∈ A.idealSide m i) (z : Cover) :
    ∃ N : ℕ, ∀ n ≥ N, v.mapTotalSheet (translateIdentity (g ^ n)) z ∈ A.side i := by
  obtain ⟨j, hj⟩ := exists_positive K z.1
  obtain ⟨N, within⟩ := A.eventually_activeStar_side_of_shadowed_powers
    P ambient dim δ hyp live along off i side (vertexAt v 1 z j)
  exact ⟨N, fun n hn => within n hn z (activeVertex_at v 1 hj)⟩

noncomputable section

/-- The geometric orbit of a region under integer deck powers. -/
abbrev geometricDeckOrbit (g : G) (O : Set Cover) (n : ℤ) : Set Cover :=
  v.mapTotalSheet (translateIdentity (g ^ n)⁻¹) ⁻¹' O

@[simp] theorem geometricDeckOrbit_zero (g : G) (O : Set Cover) :
    geometricDeckOrbit g O 0 = O := by
  ext z
  obtain ⟨x, s⟩ := z
  change (⟨x, translateIdentity (g ^ (0 : ℤ))⁻¹ s⟩ : Cover) ∈ O ↔ ⟨x, s⟩ ∈ O
  rw [zpow_zero, inv_one]
  induction s using Quotient.inductionOn
  change (⟨x, Geometry.Schreier.vertex 1 (1 * _)⟩ : Cover) ∈ O ↔ _
  rw [one_mul]
  rfl

theorem geometricDeckOrbit_shift (g : G) (O : Set Cover) (n k : ℤ) (z : Cover) :
    v.mapTotalSheet (translateIdentity (g ^ k)) z ∈ geometricDeckOrbit g O (n + k) ↔
      z ∈ geometricDeckOrbit g O n := by
  change (v.mapTotalSheet (translateIdentity (g ^ (n + k))⁻¹) ∘
    v.mapTotalSheet (translateIdentity (g ^ k))) z ∈ O ↔
      v.mapTotalSheet (translateIdentity (g ^ n)⁻¹) z ∈ O
  rw [← mapTotalSheet_deck_mul v, ← zpow_neg, ← zpow_add, show -(n + k) + k = -n by omega, zpow_neg]

theorem geometricDeckOrbit_antitone_of_first_subset (g : G) (O : Set Cover)
    (decreasing : geometricDeckOrbit g O 1 ⊆ geometricDeckOrbit g O 0) :
    Antitone (geometricDeckOrbit g O) := by
  let S := geometricDeckOrbit g O
  exact antitone_int_of_succ_le fun k z hz => by
    obtain ⟨sheet, hs⟩ := (identityDeckSheet (g ^ k)).surjective z.2
    let y : Cover := ⟨z.1, sheet⟩
    have move : v.mapTotalSheet (translateIdentity (g ^ k)) y = z := by
      rcases z with ⟨x, t⟩
      exact congrArg (fun s => (⟨x, s⟩ : Cover)) hs
    have hit : y ∈ S 1 := (geometricDeckOrbit_shift g O 1 k y).mp
      (show v.mapTotalSheet (translateIdentity (g ^ k)) y ∈ S (1 + k) by rwa [move, add_comm])
    have goes := (geometricDeckOrbit_shift g O 0 k y).mpr (decreasing hit)
    simpa only [move, zero_add] using goes

/-- Exactly one deck power takes the point into the half-open strip. -/
theorem existsUnique_deck_power_in_geometricDeckOrbit_strip (g : G) (O : Set Cover) (z : Cover)
    (threshold : ∃ last : ℤ, ∀ n, z ∈ geometricDeckOrbit g O n ↔ n ≤ last) :
    ∃! k : ℤ, v.mapTotalSheet (translateIdentity (g ^ k)) z ∈
      geometricDeckOrbit g O 0 \ geometricDeckOrbit g O 1 := by
  obtain ⟨last, ends⟩ := threshold
  have moved (k n : ℤ) : v.mapTotalSheet (translateIdentity (g ^ k)) z ∈
      geometricDeckOrbit g O n ↔ n ≤ last + k := by
    have shift := geometricDeckOrbit_shift g O (n - k) k z
    rw [sub_add_cancel] at shift
    rw [shift, ends]
    omega
  have inStrip (k : ℤ) : v.mapTotalSheet (translateIdentity (g ^ k)) z ∈
      geometricDeckOrbit g O 0 \ geometricDeckOrbit g O 1 ↔ k = -last := by
    change (v.mapTotalSheet (translateIdentity (g ^ k)) z ∈ geometricDeckOrbit g O 0 ∧
      v.mapTotalSheet (translateIdentity (g ^ k)) z ∉ geometricDeckOrbit g O 1) ↔ k = -last
    rw [moved k 0, moved k 1]
    omega
  exact ⟨-last, (inStrip _).mpr rfl, fun k hk => (inStrip k).mp hk⟩

variable {a : G} (A : LocallyShortestAxis v a)

/-- The open side of the translate at the given integer index. -/
def LocallyShortestAxis.geometricSideOrbit (g : G) (i : Bool) (n : ℤ) : Set Cover :=
  v.mapTotalSheet (translateIdentity (g ^ n)⁻¹) ⁻¹' A.side i

theorem LocallyShortestAxis.geometricSideOrbit_zero (g : G) (i : Bool) :
    A.geometricSideOrbit g i 0 = A.side i :=
  geometricDeckOrbit_zero g (A.side i)

theorem LocallyShortestAxis.geometricSideOrbit_shift (g : G) (i : Bool) (n k : ℤ) (z : Cover) :
    v.mapTotalSheet (translateIdentity (g ^ k)) z ∈ A.geometricSideOrbit g i (n + k) ↔
      z ∈ A.geometricSideOrbit g i n :=
  geometricDeckOrbit_shift g (A.side i) n k z

set_option maxHeartbeats 1000000 in
/-- The open geometric sides of consecutive disjoint translates are
nested. Every point has a last index at which it lies on the side. -/
theorem LocallyShortestAxis.geometricSideOrbit_last_of_disjoint_translate {T : Type} {ev : T → G}
    {m : Marking ev} (P : AxisPoles m a) {g : G} (H : AxisPoles m g)
    (ambient : (liftedGraph v (1 : G)).Preconnected) (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    (δ : ℕ) (hyp : Geometry.Rips.FourPoint (Geometry.wordDistance m) δ) (apart : Disjoint P.points H.points)
    (i : Bool) (positive : H.positive ∈ A.idealSide m i) (negative : H.negative ∈ A.idealSide m (!i))
    (disjoint : Disjoint A.trace (v.mapTotalSheet (translateIdentity g⁻¹) ⁻¹' A.trace)) :
    ∀ z : Cover, ∃ last : ℤ, ∀ n, z ∈ A.geometricSideOrbit g i n ↔ n ≤ last := by
  let S := A.geometricSideOrbit g i
  obtain ⟨B, trace, shore, nested⟩ :=
    A.exists_deck_translate_with_closure_side_subset P H ambient dim δ hyp apart i positive negative disjoint
  have shoreEq : regularCutSide v (MulAut.conj g a) B.shore = translateVertex g⁻¹ ⁻¹' regularCutSide v a A.shore := by
    change cutVertexSide 1 (regularCutSide v (MulAut.conj g a) B.shore) i =
      translateVertex (g ^ (1 : ℤ))⁻¹ ⁻¹' cutVertexSide 1 (regularCutSide v a A.shore) i at shore
    rw [zpow_one] at shore
    cases i
    · exact compl_injective shore
    · exact shore
  have next : B.side i = S 1 := by
    change B.side i = v.mapTotalSheet (translateIdentity (g ^ (1 : ℤ))⁻¹) ⁻¹' A.side i
    rw [zpow_one]
    exact A.side_eq_deck_preimage B g⁻¹ ambient dim trace shoreEq i
  have decreasing0 : S 1 ⊆ S 0 := by
    rw [← next, show S 0 = A.side i from A.geometricSideOrbit_zero g i]
    exact subset_closure.trans nested
  have antitone : Antitone S := geometricDeckOrbit_antitone_of_first_subset g (A.side i) decreasing0
  intro z
  obtain ⟨M, early⟩ := A.eventually_side_of_shadowed_powers P ambient dim δ hyp H.live H.along
    (Set.disjoint_left.mp apart.symm (mem_insert _ _)) i positive z
  have reverse : Function.Injective (fun n : ℤ => g⁻¹ ^ n) := by
    intro n k same
    exact H.live (by simpa using same)
  obtain ⟨N, late⟩ := A.eventually_side_of_shadowed_powers P ambient dim δ hyp reverse H.against
    (Set.disjoint_left.mp apart.symm (mem_insert_of_mem _ (mem_singleton _))) (!i) negative z
  have apartSides : Disjoint (A.side i) (A.side (!i)) := by
    cases i
    · exact (disjoint_cutGeodesicSides v 1 A.positions).symm
    · exact disjoint_cutGeodesicSides v 1 A.positions
  apply WellNestedWordProblem.GraphEnds.mem_antitone_int_iff_le_last antitone
  · refine ⟨-(M : ℤ), ?_⟩
    change v.mapTotalSheet (translateIdentity (g ^ (-(M : ℤ)))⁻¹) z ∈ A.side i
    rw [zpow_neg, inv_inv, zpow_natCast]
    exact early M le_rfl
  · refine ⟨(N : ℤ), ?_⟩
    change v.mapTotalSheet (translateIdentity (g ^ (N : ℤ))⁻¹) z ∉ A.side i
    rw [zpow_natCast, ← inv_pow]
    exact fun hit => Set.disjoint_left.mp apartSides hit (late N le_rfl)

/-- Moving the last index to zero picks a unique deck power taking a
point into the half-open geometric strip. -/
theorem LocallyShortestAxis.existsUnique_deck_power_in_geometric_period_strip (g : G) (i : Bool) (z : Cover)
    (threshold : ∃ last : ℤ, ∀ n, z ∈ A.geometricSideOrbit g i n ↔ n ≤ last) :
    ∃! k : ℤ, v.mapTotalSheet (translateIdentity (g ^ k)) z ∈
      A.geometricSideOrbit g i 0 \ A.geometricSideOrbit g i 1 :=
  existsUnique_deck_power_in_geometricDeckOrbit_strip g (A.side i) z threshold

end

end WellNestedWordProblem.AnnulusSplitting.Tracks

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.LocallyShortestAxis.side_eq_deck_preimage
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.LocallyShortestAxis.eventually_side_of_shadowed_powers
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.LocallyShortestAxis.geometricSideOrbit_last_of_disjoint_translate
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.LocallyShortestAxis.existsUnique_deck_power_in_geometric_period_strip
