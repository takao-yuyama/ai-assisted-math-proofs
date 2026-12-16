import WellNestedWordProblem.AnnulusSplitting.GeometricAlternation

/-! The odd shores adjacent to a reversing axis fragment can be
identified by strict inclusion, independently of their labels. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusAdjacentFragment {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G : Type} [Fintype V] [DecidableEq V] [Group G]
variable {K : AbstractSimplicialComplex V} {v : Voltage K G}

local notation "Cover" => CosetCover v (1 : G)
local notation "D" => liftedGraph v (1 : G)

private theorem LocallyShortestAxis.side_sign_of_common_point {a : G}
    (A : LocallyShortestAxis v a) {s t : Bool} {x : Cover}
    (hs : x ∈ A.side s) (ht : x ∈ A.side t) : s = t := by
  cases s <;> cases t
  · rfl
  · exact (Set.disjoint_left.mp (disjoint_cutGeodesicSides v 1 A.positions) ht hs).elim
  · exact (Set.disjoint_left.mp (disjoint_cutGeodesicSides v 1 A.positions) hs ht).elim
  · rfl

set_option maxHeartbeats 900000 in
/-- A homeomorphism carrying one regular trace to another carries
each complementary side onto a complementary side of the target. -/
private theorem LocallyShortestAxis.exists_side_eq_of_image_trace {a b : G}
    (B : LocallyShortestAxis v a) (C : LocallyShortestAxis v b) (f : Cover ≃ₜ Cover)
    (ambient : (D).Preconnected) (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    (i : Bool) (comes : f '' B.trace = C.trace) : ∃ j, f '' B.side i = C.side j := by
  have sideImage {c d : G} (A : LocallyShortestAxis v c) (E : LocallyShortestAxis v d)
      (h : Cover ≃ₜ Cover) (trace : h '' A.trace = E.trace) (s : Bool) :
      ∃ t, h '' A.side s ⊆ E.side t := by
    apply exists_cutGeodesicSide_of_preconnected v 1 E.positions dim
      ((A.pathConnected_side ambient s).isConnected.2.image _ h.continuous.continuousOn)
    rintro z ⟨x, hx, rfl⟩
    change h x ∉ E.trace
    rw [← trace, h.injective.mem_set_image]
    exact cutGeodesicSide_subset_compl v 1 A.positions s hx
  obtain ⟨j, inside⟩ := sideImage B C f comes i
  have back : f.symm '' C.trace = B.trace := by
    rw [← comes, Set.image_image]
    simp
  obtain ⟨k, outside⟩ := sideImage C B f.symm back j
  have insideBack : B.side i ⊆ B.side k := by
    intro x hx
    have hit := outside (mem_image_of_mem f.symm (inside (mem_image_of_mem f hx)))
    exact (f.symm_apply_apply x) ▸ hit
  obtain ⟨x, hx⟩ := (B.pathConnected_side ambient i).isConnected.1
  have agree : i = k := B.side_sign_of_common_point hx (insideBack hx)
  refine ⟨j, Subset.antisymm inside ?_⟩
  intro y hy
  exact ⟨f.symm y, agree.symm ▸ outside (mem_image_of_mem f.symm hy), f.apply_symm_apply y⟩

/-- Each side of the target is the pullback of a side of the reference
axis when the traces correspond by a deck map. -/
theorem LocallyShortestAxis.exists_side_eq_deck_preimage_of_trace {a b : G}
    (A : LocallyShortestAxis v a) (B : LocallyShortestAxis v b) (g : G)
    (ambient : (D).Preconnected) (dim : ∀ F ∈ K.faces, F.card ≤ 3) (j : Bool)
    (trace : B.trace = v.mapTotalSheet (translateIdentity g) ⁻¹' A.trace) :
    ∃ i, B.side j = v.mapTotalSheet (translateIdentity g) ⁻¹' A.side i := by
  let f := regularDeckHomeomorph v g
  have moves : f '' B.trace = A.trace := by
    change B.trace = f ⁻¹' A.trace at trace
    rw [trace]
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact hx
    · intro y hy
      refine ⟨f.symm y, ?_, f.apply_symm_apply y⟩
      change f (f.symm y) ∈ A.trace
      rwa [f.apply_symm_apply]
  obtain ⟨i, eq⟩ := B.exists_side_eq_of_image_trace A f ambient dim j moves
  refine ⟨i, ?_⟩
  change B.side j = f ⁻¹' A.side i
  rw [← eq, Set.preimage_image_eq _ f.injective]

/-- The side of a translated axis is one of the two sides of any
locally shortest axis having that translated trace. -/
theorem LocallyShortestAxis.geometricSideOrbit_eq_side_of_deck_trace {a b : G}
    (B : LocallyShortestAxis v a) (C : LocallyShortestAxis v b) (g : G) (r : ℤ) (i : Bool)
    (ambient : (D).Preconnected) (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    (trace : C.trace = v.mapTotalSheet (translateIdentity (g ^ r)⁻¹) ⁻¹' B.trace) :
    ∃ j, B.geometricSideOrbit g i r = C.side j := by
  let f := regularDeckHomeomorph v (g ^ r)
  have comes : f '' B.trace = C.trace := by
    rw [trace]
    change f '' B.trace = f.symm ⁻¹' B.trace
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa only [mem_preimage, Homeomorph.symm_apply_apply] using hx
    · intro hy
      exact ⟨f.symm y, hy, f.apply_symm_apply y⟩
  obtain ⟨j, side⟩ := B.exists_side_eq_of_image_trace C f ambient dim i comes
  have moved : f '' B.side i = B.geometricSideOrbit g i r := by
    simpa only [B.geometricSideOrbit_zero, zero_add] using B.image_geometricSideOrbit_deck g i 0 r
  exact ⟨j, moved.symm.trans side⟩

set_option maxHeartbeats 1200000 in
/-- The compact piece of a reversing middle axis is exactly the
portion in the band between the nested sides of its two neighbours. -/
theorem LocallyShortestAxis.clippedShoreBoundary_eq_between_adjacent_axes {a b c g : G}
    (B : LocallyShortestAxis v b) (A : LocallyShortestAxis v a) (C : LocallyShortestAxis v c)
    (ambient : (D).Preconnected) (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    (u j k : Bool)
    (prev : A.trace = v.mapTotalSheet (translateIdentity (g ^ (-1 : ℤ))⁻¹) ⁻¹' B.trace)
    (next : C.trace = v.mapTotalSheet (translateIdentity (g ^ (1 : ℤ))⁻¹) ⁻¹' B.trace)
    (square : Disjoint B.trace (v.mapTotalSheet (translateIdentity (g ^ (2 : ℤ))⁻¹) ⁻¹' B.trace))
    (last : ∀ x : Cover, ∃ e o : ℤ,
      (∀ n, x ∈ B.geometricSideOrbit g u (2 * n) ↔ n ≤ e) ∧
      (∀ n, x ∈ B.geometricSideOrbit g u (2 * n + 1) ↔ n ≤ o))
    (inside : closure (C.side k) ⊆ A.side j) :
    clippedShoreBoundary (B.geometricSideOrbit g u) 0 = B.trace ∩ (closure (A.side j) \ C.side k) := by
  obtain ⟨j', left⟩ := B.geometricSideOrbit_eq_side_of_deck_trace A g (-1) u ambient dim prev
  obtain ⟨k', right⟩ := B.geometricSideOrbit_eq_side_of_deck_trace C g 1 u ambient dim next
  have clipped := B.closure_geometricSideOrbit_nested_of_disjoint_square u dim square last (-1)
  rw [show (-1 : ℤ) + 2 = 1 by decide, right, left] at clipped
  have traceInside {d : G} (E : LocallyShortestAxis v d) (q : Bool) :
      E.trace ⊆ closure (E.side q) := by
    intro x hx
    change x ∈ cutGeodesicTrace v 1 E.positions at hx
    rw [← closure_cutGeodesicSide_sdiff_eq_trace E.positions dim q] at hx
    exact hx.1
  obtain ⟨y, hy⟩ := (isPathConnected_cutGeodesicTrace v 1 C.positions ⟨C.edge⟩ C.connected).isConnected.1
  have signsLeft : j' = j := A.side_sign_of_common_point
    (clipped (traceInside C k' hy)) (inside (traceInside C k hy))
  rw [signsLeft] at left clipped
  have signsRight : k' = k := by
    by_contra other
    have flip : k' = !k := Bool.eq_not_of_ne other
    obtain ⟨x, hx⟩ := (isPathConnected_cutGeodesicTrace v 1 A.positions ⟨A.edge⟩ A.connected).isConnected.1
    have outside : x ∉ A.side j := fun h => cutGeodesicSide_subset_compl v 1 A.positions j h hx
    have away : x ∉ C.side k := fun h => outside (inside (subset_closure h))
    have wrong : x ∈ closure (C.side k') := by
      rw [flip, closure_cutGeodesicSide_eq_compl_opposite C.positions dim, Bool.not_not]
      exact away
    exact outside (clipped wrong)
  rw [signsRight] at right
  unfold clippedShoreBoundary
  rw [zero_sub, zero_add, B.geometricSideOrbit_zero, closure_cutGeodesicSide_sdiff_eq_trace B.positions dim,
    left, right]

end WellNestedWordProblem.AnnulusSplitting.Tracks

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.LocallyShortestAxis.geometricSideOrbit_eq_side_of_deck_trace
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.LocallyShortestAxis.clippedShoreBoundary_eq_between_adjacent_axes
