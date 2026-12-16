import WellNestedWordProblem.AnnulusSplitting.GeometricAlternation

/-! The clipped geometric boundary descends to a compact separator
in the square cover, and the odd deck map exchanges the two sides. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron
open WellNestedWordProblem.AnnulusSplitting.Presentation

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology cyclicDeckAction
local instance instDiscreteTopologyVertex_wNAnnulusGeometricAlternationDescent {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G : Type} [Fintype V] [DecidableEq V] [Group G]
variable {K : AbstractSimplicialComplex V} {v : Voltage K G}

local notation "Cover" => CosetCover v (1 : G)

theorem mapTotalSheet_identityCosetToCoset_properties (b : G) :
    Continuous (v.mapTotalSheet (identityCosetToCoset b) : Cover → CosetCover v b) ∧
      IsOpenMap (v.mapTotalSheet (identityCosetToCoset b) : Cover → CosetCover v b) ∧
      Function.Surjective (v.mapTotalSheet (identityCosetToCoset b) : Cover → CosetCover v b) := by
  let h := regularHomeomorphIdentityCoset v
  let π := v.mapTotalSheet (identityCosetToCoset b)
  have eq : π = regularToCoset v b ∘ h.symm := by
    funext z
    obtain ⟨x, rfl⟩ := h.surjective z
    change π (h x) = regularToCoset v b (h.symm (h x))
    rw [Homeomorph.symm_apply_apply]
    obtain ⟨p, ⟨s⟩⟩ := x
    rfl
  change Continuous π ∧ IsOpenMap π ∧ Function.Surjective π
  rw [eq]
  exact ⟨(continuous_regularToCoset v b).comp h.symm.continuous,
    (isOpenMap_regularToCoset v b).comp h.symm.isOpenMap,
    (regularToCoset_isQuotientCoveringMap v b).toIsQuotientMap.surjective.comp h.symm.surjective⟩

theorem mapTotalSheet_identityCosetToCoset_equal_iff (b : G) (x y : Cover) :
    v.mapTotalSheet (identityCosetToCoset b) x = v.mapTotalSheet (identityCosetToCoset b) y ↔
      ∃ k : ℤ, regularDeckHomeomorph v (b ^ k) x = y := by
  constructor
  · obtain ⟨p, s⟩ := x
    obtain ⟨q, t⟩ := y
    induction s using Quotient.inductionOn with
    | _ u =>
      induction t using Quotient.inductionOn with
      | _ w =>
        intro eq
        have base := congrArg (fun z : CosetCover v b => z.1) eq
        change p = q at base
        subst q
        have sheets : Geometry.Schreier.vertex b u = Geometry.Schreier.vertex b w :=
          congrArg (fun z : CosetCover v b => z.2) eq
        obtain ⟨k, hit⟩ := (Geometry.Schreier.same_coset b u w).mp sheets
        have samePower : (letI := Geometry.Electric.Combing.toGroup G; b ^ k) = b ^ k :=
          congrArg (fun S : Group G => letI := S; b ^ k)
            (show Geometry.Electric.Combing.toGroup G = (inferInstance : Group G) from Group.ext rfl)
        rw [samePower] at hit
        exact ⟨k, congrArg (fun s => (⟨p, Geometry.Schreier.vertex 1 s⟩ : Cover)) hit.symm⟩
  · rintro ⟨k, rfl⟩
    exact congrArg (fun s => (⟨x.1, s⟩ : CosetCover v b))
      (identityCosetToCoset_translate_zpow b k x.2).symm

private theorem not_isCompact_univ_of_infinite_vertices (b : G) [Infinite (V × Geometry.Schreier.Vertex b)] :
    ¬ IsCompact (univ : Set (CosetCover v b)) := by
  intro compact
  obtain ⟨F, covers⟩ := finite_active_vertices v b compact
  have all : (univ : Set (V × Geometry.Schreier.Vertex b)) ⊆ F := by
    rintro x _
    obtain ⟨y, hy, active⟩ := covers (fiberAtVertex v b x.1 x.2).val (mem_univ _)
    exact (activeVertex_at_liftedVertex v b active) ▸ hy
  exact Set.infinite_univ (F.finite_toSet.subset all)

set_option maxHeartbeats 1900000 in
/-- Two interlaced geometric shores descend to two open sides of a
compact separator in the square cover. Both sides escape every
compact subset of the square cover. -/
theorem geometricDeckOrbit_alternation_descends {g : G}
    (O : Set Cover) (openO : IsOpen O)
    [Infinite (V × Geometry.Schreier.Vertex (g ^ 2))]
    (last : ∀ x : Cover, ∃ e o : ℤ,
      (∀ n, x ∈ geometricDeckOrbit g O (2 * n) ↔ n ≤ e) ∧
      (∀ n, x ∈ geometricDeckOrbit g O (2 * n + 1) ↔ n ≤ o))
    (compact : IsCompact (clippedShoreBoundary (geometricDeckOrbit g O) 0)) :
    let π := v.mapTotalSheet (identityCosetToCoset (g ^ 2))
    let S := geometricDeckOrbit g O
    let L := π '' alternatingOpenRegion S 0
    let R := π '' alternatingOpenRegion S 1
    let B := π '' (clippedShoreBoundary S 0 ∪ clippedShoreBoundary S 1)
    let f := v.mapTotalSheet (Geometry.Schreier.powerDeck g (g ^ 2) 2 rfl)
    IsCompact B ∧ IsOpen L ∧ IsOpen R ∧ Disjoint L R ∧ Bᶜ = L ∪ R ∧
      π ⁻¹' B = ⋃ i : ℤ, clippedShoreBoundary S i ∧ f '' L = R ∧ f '' R = L ∧
      ∀ C, IsCompact C → (L \ C).Nonempty ∧ (R \ C).Nonempty := by
  let π := v.mapTotalSheet (identityCosetToCoset (g ^ 2))
  let S := geometricDeckOrbit g O
  let U := alternatingOpenRegion S 0
  let W := alternatingOpenRegion S 1
  let K₀ := clippedShoreBoundary S 0
  let K₁ := clippedShoreBoundary S 1
  let B := π '' (K₀ ∪ K₁)
  let L := π '' U
  let R := π '' W
  obtain ⟨cont, opened, onto⟩ := mapTotalSheet_identityCosetToCoset_properties (v := v) (g ^ 2)
  have power (k : ℤ) : g ^ (2 * k) = (g ^ (2 : ℕ)) ^ k := by
    rw [zpow_mul, show g ^ (2 : ℤ) = g ^ (2 : ℕ) from zpow_natCast g 2]
  have slide (i k : ℤ) (x : Cover) : regularDeckHomeomorph v (g ^ k) x ∈ S (i + k) ↔ x ∈ S i :=
    geometricDeckOrbit_shift g O i k x
  have one (i : ℤ) (x : Cover) : regularDeckHomeomorph v g x ∈ S (i + 1) ↔ x ∈ S i := by
    simpa only [zpow_one] using slide i 1 x
  have commute (k : ℤ) (x : Cover) : π (regularDeckHomeomorph v (g ^ (2 * k)) x) = π x := by
    rw [power]
    exact (mapTotalSheet_identityCosetToCoset_equal_iff (v := v) (g ^ 2) x _).mpr ⟨k, rfl⟩ |>.symm
  have same {x y : Cover} (eq : π x = π y) (r : ℤ) :
      y ∈ alternatingOpenRegion S r ↔ x ∈ alternatingOpenRegion S r := by
    obtain ⟨k, moved⟩ := (mapTotalSheet_identityCosetToCoset_equal_iff (v := v) (g ^ 2) x y).mp eq
    rw [← power] at moved
    rw [← moved]
    exact alternatingOpenRegion_move_even S _ k r (fun i z => slide i (2 * k) z) x
  have memL (x : Cover) : π x ∈ L ↔ x ∈ U := by
    constructor
    · rintro ⟨y, onY, eq⟩
      exact (same eq 0).mpr onY
    · exact mem_image_of_mem π
  have memR (x : Cover) : π x ∈ R ↔ x ∈ W := by
    constructor
    · rintro ⟨y, onY, eq⟩
      exact (same eq 1).mpr onY
    · exact mem_image_of_mem π
  have imageK₁ : regularDeckHomeomorph v g '' K₀ = K₁ := by
    ext y
    obtain ⟨x, rfl⟩ := (regularDeckHomeomorph v g).surjective y
    rw [(regularDeckHomeomorph v g).injective.mem_set_image]
    simpa only [zero_add] using (clippedShoreBoundary_move S _ one 0 x).symm
  have compactK₁ : IsCompact K₁ := imageK₁ ▸ compact.image (regularDeckHomeomorph v g).continuous
  have compactB : IsCompact B := (compact.union compactK₁).image cont
  have opens (n : ℤ) : IsOpen (S n) :=
    openO.preimage (continuous_mapTotalSheet_deck (g ^ n)⁻¹)
  have openL : IsOpen L := opened _ (isOpen_alternatingOpenRegion S opens 0)
  have openR : IsOpen R := opened _ (isOpen_alternatingOpenRegion S opens 1)
  have apart : Disjoint L R := by
    apply Set.disjoint_left.mpr
    intro y hl hr
    obtain ⟨x, rfl⟩ := onto y
    exact Set.disjoint_left.mp (disjoint_alternatingOpenRegions S last) ((memL x).mp hl) ((memR x).mp hr)
  have boundaryEq : π '' (⋃ i : ℤ, clippedShoreBoundary S i) = B := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨x, inside, rfl⟩
      obtain ⟨i, onI⟩ := mem_iUnion.mp inside
      let k := -(i / 2)
      have index : i + 2 * k = 0 ∨ i + 2 * k = 1 := by dsimp [k]; omega
      have onShift := (clippedShoreBoundary_move S _ (fun j z => slide j (2 * k) z) i x).mpr onI
      refine ⟨regularDeckHomeomorph v (g ^ (2 * k)) x, ?_, commute k x⟩
      rcases index with at₀ | at₁
      · exact Or.inl (by simpa only [at₀] using onShift)
      · exact Or.inr (by simpa only [at₁] using onShift)
    · rintro _ ⟨x, left | right, rfl⟩
      · exact ⟨x, mem_iUnion.mpr ⟨0, left⟩, rfl⟩
      · exact ⟨x, mem_iUnion.mpr ⟨1, right⟩, rfl⟩
  have cover : Bᶜ = L ∪ R := by
    ext p
    obtain ⟨x, rfl⟩ := onto p
    rw [mem_compl_iff, mem_union, memL, memR, ← boundaryEq, ← compl_union_alternatingOpenRegion_eq S last]
    constructor
    · intro outside
      by_contra off
      exact outside ⟨x, off, rfl⟩
    · intro inside
      rintro ⟨y, off, eq⟩
      exact off (inside.elim (fun h => Or.inl ((same eq 0).mp h)) (fun h => Or.inr ((same eq 1).mp h)))
  have liftCover : π ⁻¹' B = ⋃ i : ℤ, clippedShoreBoundary S i := by
    ext x
    change π x ∈ B ↔ _
    rw [← compl_union_alternatingOpenRegion_eq S last, mem_compl_iff, mem_union, ← memL, ← memR,
      ← mem_union, ← cover, mem_compl_iff, not_not]
  let f := v.mapTotalSheet (Geometry.Schreier.powerDeck g (g ^ 2) 2 rfl)
  have eqF : f ∘ π = π ∘ regularDeckHomeomorph v g := by
    funext z
    obtain ⟨p, t⟩ := z
    induction t using Quotient.inductionOn
    rfl
  have contF : Continuous f := (opened.isQuotientMap cont onto).continuous_iff.mpr
    (eqF.symm ▸ cont.comp (regularDeckHomeomorph v g).continuous)
  have deckL : regularDeckHomeomorph v g '' U = W := by
    ext y
    obtain ⟨x, rfl⟩ := (regularDeckHomeomorph v g).surjective y
    rw [(regularDeckHomeomorph v g).injective.mem_set_image]
    exact (alternatingOpenRegion_move_one S _ one x).1.symm
  have deckR : regularDeckHomeomorph v g '' W = U := by
    ext y
    obtain ⟨x, rfl⟩ := (regularDeckHomeomorph v g).surjective y
    rw [(regularDeckHomeomorph v g).injective.mem_set_image]
    exact (alternatingOpenRegion_move_one S _ one x).2.symm
  have swapL : f '' L = R := by
    change f '' (π '' U) = π '' W
    rw [image_image]
    change (f ∘ π) '' U = π '' W
    rw [eqF]
    exact (image_image π (regularDeckHomeomorph v g) U).symm.trans (congrArg (fun Z => π '' Z) deckL)
  have swapR : f '' R = L := by
    change f '' (π '' W) = π '' U
    rw [image_image]
    change (f ∘ π) '' W = π '' U
    rw [eqF]
    exact (image_image π (regularDeckHomeomorph v g) W).symm.trans (congrArg (fun Z => π '' Z) deckR)
  refine ⟨compactB, openL, openR, apart, cover, liftCover, swapL, swapR, fun C compactC => ?_⟩
  have exhausts : univ ⊆ B ∪ (L ∪ R) := by rw [← cover, union_compl_self]
  have impossible {Z : Set (CosetCover v (g ^ 2))} (subset : univ ⊆ B ∪ (C ∪ Z)) (cZ : IsCompact Z) : False :=
    not_isCompact_univ_of_infinite_vertices (v := v) (g ^ 2)
      ((compactB.union (compactC.union cZ)).of_isClosed_subset isClosed_univ subset)
  constructor
  · by_contra missed
    have subL : L ⊆ C := by
      intro x hx
      by_contra out
      exact missed ⟨x, hx, out⟩
    have subR : R ⊆ f '' C := swapL ▸ image_mono subL
    exact impossible (exhausts.trans (union_subset_union_right _ (union_subset_union subL subR))) (compactC.image contF)
  · by_contra missed
    have subR : R ⊆ C := by
      intro x hx
      by_contra out
      exact missed ⟨x, hx, out⟩
    have subL : L ⊆ f '' C := swapR ▸ image_mono subR
    have subAll := exhausts.trans (union_subset_union_right B (union_subset_union subL subR))
    rw [union_comm (f '' C) C] at subAll
    exact impossible subAll (compactC.image contF)

/-- Descent of the alternating sides of a locally shortest axis. -/
theorem LocallyShortestAxis.geometric_alternation_descends {a g : G}
    (A : LocallyShortestAxis v a) (s : Bool) (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    [Infinite (V × Geometry.Schreier.Vertex (g ^ 2))]
    (last : ∀ x : Cover, ∃ e o : ℤ,
      (∀ n, x ∈ A.geometricSideOrbit g s (2 * n) ↔ n ≤ e) ∧
      (∀ n, x ∈ A.geometricSideOrbit g s (2 * n + 1) ↔ n ≤ o))
    (compact : IsCompact (clippedShoreBoundary (A.geometricSideOrbit g s) 0)) :
    let π := v.mapTotalSheet (identityCosetToCoset (g ^ 2))
    let S := A.geometricSideOrbit g s
    let L := π '' alternatingOpenRegion S 0
    let R := π '' alternatingOpenRegion S 1
    let B := π '' (clippedShoreBoundary S 0 ∪ clippedShoreBoundary S 1)
    let f := v.mapTotalSheet (Geometry.Schreier.powerDeck g (g ^ 2) 2 rfl)
    IsCompact B ∧ IsOpen L ∧ IsOpen R ∧ Disjoint L R ∧ Bᶜ = L ∪ R ∧
      π ⁻¹' B = ⋃ i : ℤ, clippedShoreBoundary S i ∧ f '' L = R ∧ f '' R = L ∧
      ∀ C, IsCompact C → (L \ C).Nonempty ∧ (R \ C).Nonempty :=
  geometricDeckOrbit_alternation_descends (A.side s) (isOpen_cutGeodesicSide v 1 A.positions dim s)
    last compact

end WellNestedWordProblem.AnnulusSplitting.Tracks

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.LocallyShortestAxis.geometric_alternation_descends
