import WellNestedWordProblem.AnnulusSplitting.PeriodicVertexSides

/-! Both poles of a preserving translate with disjoint second translate
lie on the same signed ideal side of the reference axis. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.RayBoundary

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusPreservingSquarePoles {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G T : Type} [Fintype V] [DecidableEq V] [Group G] {ev : T → G}
variable {K : AbstractSimplicialComplex V} {v : Voltage K G} {m : Marking ev}

local notation "D" => liftedGraph v (1 : G)
local notation "BoundaryAtOne" => Boundary (Geometry.wordDistance m) (1 : G)

set_option maxHeartbeats 1500000 in
/-- In the preserving configuration of Lemma 9.1, disjointness of
the square translate forces the translating element's poles to lie
on one ideal side of the reference axis. -/
theorem poles_share_idealSide_of_preserving_crossing_disjoint_square
    [SimplyConnectedSpace (Presentation.RegularCover v)]
    (ambient : (D).Preconnected) (oneEnd : Subsingleton (D).end) (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    (δ : ℕ) (hyp : Geometry.Rips.FourPoint (Geometry.wordDistance m) δ) {a g : G}
    (A : LocallyShortestAxis v a) (P : AxisPoles m a) (H : AxisPoles m g)
    (apart : Disjoint P.points (boundaryAction m δ hyp g '' P.points))
    (meet : (A.trace ∩ v.mapTotalSheet (translateIdentity g⁻¹) ⁻¹' A.trace).Nonempty)
    (square : Disjoint A.trace (v.mapTotalSheet (translateIdentity (g ^ 2)⁻¹) ⁻¹' A.trace))
    (s : Bool) (forward : boundaryAction m δ hyp g P.positive ∈ A.idealSide m s)
    (backward : boundaryAction m δ hyp g⁻¹ P.positive ∈ A.idealSide m (!s)) :
    ∃ t : Bool, H.positive ∈ A.idealSide m t ∧ H.negative ∈ A.idealSide m t := by
  let α := boundaryAction m δ hyp
  let Q := P.translatedBy δ hyp g
  let W := P.translatedBy δ hyp (g ^ 2)
  let H₂ := H.positivePower (by decide : (2 : ℕ) ≠ 0)
  obtain ⟨B, traceB, movesB⟩ := A.exists_deck_translate δ hyp dim g
  obtain ⟨C, traceC, movesC⟩ := A.exists_deck_translate δ hyp dim (g ^ 2)
  have hit : (A.trace ∩ B.trace).Nonempty := traceB.symm ▸ meet
  have disjoint : Disjoint A.trace C.trace := traceC.symm ▸ square
  have moveP : α g '' P.points = Q.points := (P.translatedBy_points δ hyp g).symm
  have apartAB : Disjoint P.points Q.points := moveP ▸ apart
  have moveBC (j : Bool) : α g '' B.idealSide m j = C.idealSide m j := by
    rw [← movesB j, Set.image_image, ← movesC j, pow_two, map_mul]
    rfl
  have apartBC : Disjoint Q.points W.points := by
    have moveQ : α g '' Q.points = W.points := by
      rw [← moveP, AxisPoles.translatedBy_points, Set.image_image, pow_two, map_mul]
      rfl
    rw [← moveQ, ← moveP]
    exact disjoint_image_of_injective (α g).injective apart
  have offH := P.disjoint_of_disjoint_translate H δ hyp apart
  have fixed (x : BoundaryAtOne) (hx : x ∈ H.points) : α (g ^ 2) x = x :=
    H₂.period_fixes δ hyp (show x ∈ H₂.points from hx)
  have offC : Disjoint H.points W.points := by
    have fixedImage : α (g ^ 2) '' H.points = H.points := by
      apply Set.Subset.antisymm
      · rintro _ ⟨x, hx, rfl⟩
        change α (g ^ 2) x ∈ H.points
        rw [fixed x hx]
        exact hx
      · intro x hx
        exact ⟨x, hx, fixed x hx⟩
    rw [AxisPoles.translatedBy_points, ← fixedImage]
    exact disjoint_image_of_injective (α (g ^ 2)).injective offH.symm
  have atB : P.positive ∈ B.idealSide m (!s) := by
    rw [← movesB (!s)]
    refine ⟨α g⁻¹ P.positive, backward, ?_⟩
    rw [← Homeomorph.mul_apply, ← map_mul, mul_inv_cancel, map_one]
    rfl
  have negB : P.negative ∈ B.idealSide m s := by
    obtain ⟨i, pos, neg⟩ := A.poles_on_opposite_idealSides P B Q ambient oneEnd dim δ hyp
      (P.trivial_common_period_of_disjoint Q δ hyp apartAB) hit
    have sign := B.sign_unique_off_poles Q ambient dim δ hyp
      (Set.disjoint_left.mp apartAB (mem_insert _ _)) pos atB
    simpa only [sign, Bool.not_not] using neg
  have negA : Q.negative ∈ A.idealSide m (!s) := by
    obtain ⟨i, pos, neg⟩ := B.poles_on_opposite_idealSides Q A P ambient oneEnd dim δ hyp
      (Q.trivial_common_period_of_disjoint P δ hyp apartAB.symm) (inter_comm A.trace B.trace ▸ hit)
    have sign := A.sign_unique_off_poles P ambient dim δ hyp
      (Set.disjoint_left.mp apartAB.symm (mem_insert _ _)) pos forward
    exact sign ▸ neg
  have posC : Q.positive ∈ C.idealSide m (!s) := (moveBC (!s)) ▸ ⟨P.positive, atB, rfl⟩
  have negC : Q.negative ∈ C.idealSide m s := (moveBC s) ▸ ⟨P.negative, negB, rfl⟩
  have violates {x : BoundaryAtOne} {h : G} (live : Function.Injective (fun z : ℤ => h ^ z))
      (path : Shadows m (repr x) (fun n : ℕ => h ^ n)) (point : x ∈ Q.points) (t : Bool)
      (both : x ∈ A.idealSide m t ∩ C.idealSide m (!t)) :
      ¬ (A.vertexSide t ⊆ C.vertexSide t) := by
    intro subset
    obtain ⟨N, sideA⟩ := A.eventually_vertexSide_of_shadowed_powers P ambient dim δ hyp live path
      (Set.disjoint_left.mp apartAB.symm point) t both.1 0
    obtain ⟨M, sideC⟩ := C.eventually_vertexSide_of_shadowed_powers W ambient dim δ hyp live path
      (Set.disjoint_left.mp apartBC point) (!t) both.2 0
    let z := (A.edge.val.1.1, Geometry.Schreier.vertex (1 : G) (h ^ (max N M)))
    have label : z.2.out = h ^ (max N M) := identityCoset_injective (Quotient.out_eq z.2)
    have close : (Geometry.wordDistance m).d (h ^ (max N M)) z.2.out ≤ 0 := by
      rw [label, (Geometry.wordDistance m).refl]
    have outside := sideC (max N M) (le_max_right N M) z close
    rw [C.vertexSide_not] at outside
    exact outside (subset (sideA (max N M) (le_max_left N M) z close))
  have reverse : Function.Injective (fun z : ℤ => (MulAut.conj g a)⁻¹ ^ z) := by
    intro i j same
    exact Q.live (by simpa only [inv_zpow, inv_inv] using congrArg (fun x : G => x⁻¹) same)
  have noNest : ¬ (A.vertexSide s ⊆ C.vertexSide s) ∧ ¬ (C.vertexSide s ⊆ A.vertexSide s) := by
    refine ⟨violates Q.live Q.along (mem_insert _ _) s ⟨forward, posC⟩, fun subset => ?_⟩
    apply violates reverse Q.against (mem_insert_of_mem _ (mem_singleton _)) (!s)
      ⟨negA, by simpa only [Bool.not_not] using negC⟩
    rw [A.vertexSide_not, C.vertexSide_not]
    exact compl_subset_compl.mpr subset
  have split (x y : BoundaryAtOne) (atX : x ∈ H.points) (atY : y ∈ H.points)
      (inX : x ∈ A.idealSide m s) (inY : y ∈ A.idealSide m (!s)) : False := by
    have shift (j : Bool) {w : BoundaryAtOne} (h : w ∈ H.points) (side : w ∈ A.idealSide m j) :
        w ∈ C.idealSide m j := by
      rw [← movesC j]
      exact ⟨w, side, fixed w h⟩
    exact (A.vertexSides_comparable_of_disjoint_traces C P W ambient dim δ hyp disjoint s s
      ⟨inX, shift s atX inX⟩ ⟨inY, shift (!s) atY inY⟩
      (Set.disjoint_left.mp offC atX) (Set.disjoint_left.mp offC atY)).elim noNest.1 noNest.2
  have sides (x : BoundaryAtOne) : x ∈ A.idealSide m s ∨ x ∈ A.idealSide m (!s) := by
    change x ∈ A.idealSide m s ∪ A.idealSide m (!s)
    rw [(A.idealSide_properties P ambient dim δ hyp s).2.1]
    exact mem_univ x
  rcases sides H.positive with h | h <;> rcases sides H.negative with k | k
  · exact ⟨s, h, k⟩
  · exact (split _ _ (mem_insert _ _) (mem_insert_of_mem _ (mem_singleton _)) h k).elim
  · exact (split _ _ (mem_insert_of_mem _ (mem_singleton _)) (mem_insert _ _) k h).elim
  · exact ⟨!s, h, k⟩

end WellNestedWordProblem.AnnulusSplitting.Tracks

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.poles_share_idealSide_of_preserving_crossing_disjoint_square
