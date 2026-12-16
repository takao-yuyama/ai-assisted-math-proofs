import WellNestedWordProblem.AnnulusSplitting.NestedVertexOrbit
import WellNestedWordProblem.AnnulusSplitting.FiniteVertexStrip
import WellNestedWordProblem.AnnulusSplitting.CrossingOrientation
import WellNestedWordProblem.AnnulusSplitting.PowerDeckCuts

/-! Construct the two-ended square cover in the orientation-reversing
case of the periodic pattern construction in §9. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.RayBoundary

noncomputable section

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusReversingPeriodicCut {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G T : Type} [Fintype V] [DecidableEq V] [Group G] {ev : T → G}
variable {K : AbstractSimplicialComplex V} {v : Voltage K G} {m : Marking ev}

local notation "D" => liftedGraph v (1 : G)
local notation "Vertex" => (V × Geometry.Schreier.Vertex (1 : G))
local notation "BoundaryAtOne" => Boundary (Geometry.wordDistance m) (1 : G)

set_option maxHeartbeats 1500000 in
/-- The vertex form of the reversing periodic pattern. When the
first translate crosses with reversed orientation and the square
translate is disjoint, alternating the nested shores produces a
finite cut in the square cover. -/
theorem exists_squareCover_finiteCut_of_reversing_crossing
    [SimplyConnectedSpace (Presentation.RegularCover v)]
    (ambient : (D).Preconnected) (oneEnd : Subsingleton (D).end) (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    (δ : ℕ) (hyp : Geometry.Rips.FourPoint (Geometry.wordDistance m) δ) {a g : G}
    (A : LocallyShortestAxis v a) (P : AxisPoles m a) (H : AxisPoles m g)
    (apart : Disjoint P.points (boundaryAction m δ hyp g '' P.points))
    (meet : (A.trace ∩ v.mapTotalSheet (translateIdentity g⁻¹) ⁻¹' A.trace).Nonempty)
    (square : Disjoint A.trace (v.mapTotalSheet (translateIdentity (g ^ (2 : ℤ))⁻¹) ⁻¹' A.trace))
    (t : Bool) (forward : boundaryAction m δ hyp g P.positive ∈ A.idealSide m t)
    (backward : boundaryAction m δ hyp g⁻¹ P.positive ∈ A.idealSide m t) :
    ∃ U : Set (V × Geometry.Schreier.Vertex (g ^ 2)), FiniteCut (liftedGraph v (g ^ 2)) U := by
  let α := boundaryAction m δ hyp
  let Q := P.translatedBy δ hyp g
  let R := P.translatedBy δ hyp g⁻¹
  let W := P.translatedBy δ hyp (g ^ (2 : ℤ))
  have comp : ((α g : BoundaryAtOne → BoundaryAtOne) ∘ (α g : BoundaryAtOne → BoundaryAtOne)) =
      (α (g ^ (2 : ℤ)) : BoundaryAtOne → BoundaryAtOne) := by
    funext x
    change α g (α g x) = α (g ^ (2 : ℤ)) x
    change α g (α g x) = α (g ^ ((2 : ℕ) : ℤ)) x
    rw [zpow_natCast, pow_two, map_mul, Homeomorph.mul_apply]
  have rightInv (x : BoundaryAtOne) : α g (α g⁻¹ x) = x := by
    rw [← Homeomorph.mul_apply, ← map_mul, mul_inv_cancel, map_one]
    rfl
  have leftInv (x : BoundaryAtOne) : α g⁻¹ (α g x) = x := by
    rw [← Homeomorph.mul_apply, ← map_mul, inv_mul_cancel, map_one]
    rfl
  obtain ⟨B, shoreB, traceB, movesB⟩ := A.exists_deck_translate_with_shore δ hyp dim g
  obtain ⟨C, shoreC, _, movesC⟩ := A.exists_deck_translate_with_shore δ hyp dim (g ^ (2 : ℤ))
  obtain ⟨E, shoreE, _, movesE⟩ := A.exists_deck_translate_with_shore δ hyp dim g⁻¹
  have hit : (A.trace ∩ B.trace).Nonempty := traceB.symm ▸ meet
  have moveP : α g '' P.points = Q.points := (P.translatedBy_points δ hyp g).symm
  have apartB : Disjoint P.points Q.points := moveP ▸ apart
  have apartE : Disjoint P.points R.points := by
    rw [AxisPoles.translatedBy_points, Set.disjoint_left]
    rintro _ hx ⟨y, hy, rfl⟩
    exact Set.disjoint_left.mp apart hy ⟨α g⁻¹ y, hx, rightInv y⟩
  have moveQ : α g '' Q.points = W.points := by
    rw [← moveP, AxisPoles.translatedBy_points, Set.image_image]
    change ((α g : BoundaryAtOne → BoundaryAtOne) ∘ (α g : BoundaryAtOne → BoundaryAtOne)) '' P.points =
      α (g ^ (2 : ℤ)) '' P.points
    rw [comp]
  have apartBC : Disjoint Q.points W.points := by
    apply Set.disjoint_left.mpr
    intro z hzQ hzW
    obtain ⟨x, hx, eqX⟩ := moveP.symm ▸ hzQ
    obtain ⟨y, hy, eqY⟩ := moveQ.symm ▸ hzW
    exact Set.disjoint_left.mp apartB hx ((α g).injective (eqY.trans eqX.symm) ▸ hy)
  have independentAB := P.trivial_common_period_of_disjoint Q δ hyp apartB
  have independentBA := Q.trivial_common_period_of_disjoint P δ hyp apartB.symm
  have positiveAB : P.positive ∈ B.idealSide m t := movesB t ▸ ⟨_, backward, rightInv P.positive⟩
  have negativeAB : P.negative ∈ B.idealSide m (!t) := by
    obtain ⟨i, pos, neg⟩ := A.poles_on_opposite_idealSides P B Q ambient oneEnd dim δ hyp independentAB hit
    have sign := B.sign_unique_off_poles Q ambient dim δ hyp
      (Set.disjoint_left.mp apartB (mem_insert _ _)) pos positiveAB
    exact sign ▸ neg
  have negativeBA : Q.negative ∈ A.idealSide m (!t) := by
    obtain ⟨i, pos, neg⟩ := B.poles_on_opposite_idealSides Q A P ambient oneEnd dim δ hyp independentBA
      (inter_comm A.trace B.trace ▸ hit)
    have sign := A.sign_unique_off_poles P ambient dim δ hyp
      (Set.disjoint_left.mp apartB.symm (mem_insert _ _)) pos forward
    exact sign ▸ neg
  have moveBC (i : Bool) : α g '' B.idealSide m i = C.idealSide m i := by
    rw [← movesB i, Set.image_image]
    change ((α g : BoundaryAtOne → BoundaryAtOne) ∘ (α g : BoundaryAtOne → BoundaryAtOne)) '' A.idealSide m i =
      C.idealSide m i
    rw [comp, movesC]
  have off := P.disjoint_of_disjoint_translate H δ hyp apart
  obtain ⟨s, pos, neg⟩ := poles_in_opposite_ideal_corners_of_reversing_crossing
    ambient oneEnd dim δ hyp g A B P H movesB independentAB hit t positiveAB forward
  let S := A.vertexSideOrbit g s
  have last := A.vertexSideOrbit_thresholds_of_disjoint_square P H ambient dim δ hyp off s pos.1 neg.1 square
  have side0 : A.vertexSide s = S 0 := (A.vertexSideOrbit_zero g s).symm
  have side1 : B.vertexSide s = S 1 := by
    change B.vertexSide s = translateVertex (g ^ (1 : ℤ))⁻¹ ⁻¹' A.vertexSide s
    rw [zpow_one]
    exact A.vertexSide_eq_of_deck_shore B g shoreB s
  have side2 : C.vertexSide s = S 2 := A.vertexSideOrbit_eq_of_deck_shore C shoreC s
  have sideNeg : E.vertexSide s = S (-1) := by
    change E.vertexSide s = translateVertex (g ^ (-1 : ℤ))⁻¹ ⁻¹' A.vertexSide s
    rw [zpow_neg, zpow_one]
    exact A.vertexSide_eq_of_deck_shore E g⁻¹ shoreE s
  have finite0 : (stripFrontier D S 0).Finite := by
    have small := finite_vertexStripFrontier_of_agreeing_poles A E B P R Q ambient dim δ hyp apartE apartB s s t
      (movesE t ▸ ⟨Q.positive, forward, leftInv P.positive⟩) positiveAB
      (movesE (!t) ▸ ⟨Q.negative, negativeBA, leftInv P.negative⟩) negativeAB
    rw [side0, sideNeg, side1] at small
    simpa only [stripFrontier, stripCrossing, zero_sub, zero_add] using small
  have finite1 : (stripFrontier D S 1).Finite := by
    have small := finite_vertexStripFrontier_of_agreeing_poles B A C Q P W ambient dim δ hyp apartB.symm apartBC s s t
      forward (moveBC t ▸ ⟨P.positive, positiveAB, rfl⟩)
      negativeBA (moveBC (!t) ▸ ⟨P.negative, negativeAB, rfl⟩)
    rw [side0, side1, side2] at small
    simpa only [stripFrontier, stripCrossing, sub_self, one_add_one_eq_two] using small
  let π := identityGraphToCoset v (g ^ 2)
  have power (k : ℤ) : g ^ (2 * k) = (g ^ 2) ^ k := by
    have eq := zpow_mul g ((2 : ℕ) : ℤ) k
    rw [zpow_natCast] at eq
    exact eq
  have fixed (k : ℤ) (x : Vertex) : π (vertexDeckPower g (2 * k) x) = π x := by
    change identityGraphToCoset v (g ^ 2) (translateVertex (g ^ (2 * k)) x) = identityGraphToCoset v (g ^ 2) x
    rw [power]
    exact project_translate k x
  have fibres {x y : Vertex} (eq : π x = π y) : ∃ k : ℤ, vertexDeckPower g (2 * k) x = y := by
    obtain ⟨k, moved⟩ := same_fiber_translate eq
    refine ⟨k, ?_⟩
    rw [vertexDeckPower_apply, power, ← moved]
  have commutes (x : Vertex) : π (vertexDeckPower g 1 x) = powerDeckVertex g 2 (π x) := by
    rw [vertexDeckPower_apply, zpow_one]
    obtain ⟨i, sheet⟩ := x
    induction sheet using Quotient.inductionOn
    rfl
  have infinite : Infinite (V × Geometry.Schreier.Vertex (g ^ 2)) := by
    let y (j : ℤ) : Vertex := (A.edge.val.1.1, Geometry.Schreier.vertex 1 (a ^ j))
    have label (j : ℤ) : (y j).2.out = a ^ j :=
      identityCoset_injective (Quotient.out_eq (Geometry.Schreier.vertex 1 (a ^ j)))
    let H₂ := H.positivePower (by decide : (2 : ℕ) ≠ 0)
    have independent := H₂.trivial_common_period_of_disjoint P δ hyp off.symm
    apply Infinite.of_injective (fun j : ℤ => π (y j))
    intro i j eq
    obtain ⟨k, moved⟩ := same_fiber_translate eq
    have labels := congrArg (fun x : Vertex => x.2.out) moved
    rw [translated_vertex_out, label, label] at labels
    have period : (g ^ 2) ^ k = a ^ (j - i) := by
      rw [zpow_sub, labels, mul_assoc, mul_inv_cancel, mul_one]
    have zero : j - i = 0 := P.live (by simpa only [zpow_zero] using period.symm.trans (independent k (j - i) period))
    omega
  refine ⟨π '' alternatingSide S, ?_⟩
  exact finiteCut_of_alternatingStrips D (liftedGraph v (g ^ 2)) π (powerDeckVertex g 2)
    (identityGraphToCoset_surjective v (g ^ 2)) (fun adj => identityGraphToCoset_lift v (g ^ 2) adj)
    (A.vertexSideOrbit_shift g s) (fun k {_ _} edge => translateVertex_adj (g ^ k) edge)
    fixed fibres commutes last (finite0.image π) (finite1.image π)

end

end WellNestedWordProblem.AnnulusSplitting.Tracks

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.exists_squareCover_finiteCut_of_reversing_crossing
