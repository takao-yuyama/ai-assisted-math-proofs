import WellNestedWordProblem.AnnulusSplitting.CornerOrder
import WellNestedWordProblem.AnnulusSplitting.TranslateNormalization

/-! A crossing translate whose square pole changes side at the
preceding power of the period of the middle axis. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.RayBoundary

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusNormalizedCrossing {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G T : Type} [Fintype V] [DecidableEq V] [Group G] {ev : T → G}
variable {K : AbstractSimplicialComplex V} {v : Voltage K G} {m : Marking ev}

local notation "D" => liftedGraph v (1 : G)
local notation "X" => Boundary (Geometry.wordDistance m) (1 : G)

/-- The transported middle axis, with the square pole normalized
relative to the cyclic motion along that middle axis. -/
structure NormalizedAxisCrossing {a : G} (A : LocallyShortestAxis v a) (P : AxisPoles m a)
    (δ : ℕ) (hyp : Geometry.Rips.FourPoint (Geometry.wordDistance m) δ) (s : Bool) where
  deck : G
  middle : LocallyShortestAxis v (MulAut.conj deck a)
  trace_eq : middle.trace = v.mapTotalSheet (translateIdentity deck⁻¹) ⁻¹' A.trace
  sides_eq : ∀ j, boundaryAction m δ hyp deck '' A.idealSide m j = middle.idealSide m j
  apart : Disjoint P.points (P.translatedBy δ hyp deck).points
  meets : (A.trace ∩ middle.trace).Nonempty
  forward : (P.translatedBy δ hyp deck).positive ∈ A.idealSide m s
  square_positive : boundaryAction m δ hyp (deck ^ 2) P.positive ∈ A.idealSide m s
  previous_positive : boundaryAction m δ hyp ((MulAut.conj deck a)⁻¹ * deck ^ 2)
    P.positive ∈ A.idealSide m (!s)

namespace NormalizedAxisCrossing

variable {a : G} {A : LocallyShortestAxis v a} {P : AxisPoles m a}
variable {δ : ℕ} {hyp : Geometry.Rips.FourPoint (Geometry.wordDistance m) δ} {s : Bool}

noncomputable abbrev poles (N : NormalizedAxisCrossing A P δ hyp s) := P.translatedBy δ hyp N.deck

abbrev squareTrace (N : NormalizedAxisCrossing A P δ hyp s) :=
  v.mapTotalSheet (translateIdentity (N.deck ^ 2)⁻¹) ⁻¹' A.trace

/-- The trace obtained from the square by the preceding power of the
period of the middle axis. -/
abbrev previousTrace (N : NormalizedAxisCrossing A P δ hyp s) :=
  v.mapTotalSheet (translateIdentity ((MulAut.conj N.deck a)⁻¹ * N.deck ^ 2)⁻¹) ⁻¹' A.trace

theorem trivial_common_period (N : NormalizedAxisCrossing A P δ hyp s) :
    ∀ i j : ℤ, a ^ i = (MulAut.conj N.deck a) ^ j → a ^ i = 1 :=
  P.trivial_common_period_of_disjoint N.poles δ hyp N.apart

theorem backward_of_middle_side (N : NormalizedAxisCrossing A P δ hyp s)
    {x : X} {j : Bool} (h : x ∈ N.middle.idealSide m j) :
    boundaryAction m δ hyp N.deck⁻¹ x ∈ A.idealSide m j := by
  obtain ⟨y, inSide, equal⟩ := (N.sides_eq j).symm ▸ h
  have inverse : boundaryAction m δ hyp N.deck⁻¹ x = y := by
    rw [← equal, ← Homeomorph.mul_apply, ← map_mul, inv_mul_cancel, map_one]
    rfl
  exact inverse.symm ▸ inSide

theorem negative (N : NormalizedAxisCrossing A P δ hyp s)
    [SimplyConnectedSpace (Presentation.RegularCover v)] (ambient : (D).Preconnected)
    (oneEnd : Subsingleton (D).end) (dim : ∀ F ∈ K.faces, F.card ≤ 3) :
    N.poles.negative ∈ A.idealSide m (!s) := by
  obtain ⟨j, pos, neg⟩ := N.middle.poles_on_opposite_idealSides N.poles A P ambient oneEnd dim δ hyp
    (N.poles.trivial_common_period_of_disjoint P δ hyp N.apart.symm) (inter_comm A.trace N.middle.trace ▸ N.meets)
  have sign := A.sign_unique_off_poles P ambient dim δ hyp
    (Set.disjoint_left.mp N.apart.symm (mem_insert _ _)) pos N.forward
  exact sign ▸ neg

theorem reference_negative (N : NormalizedAxisCrossing A P δ hyp s)
    [SimplyConnectedSpace (Presentation.RegularCover v)] (ambient : (D).Preconnected)
    (oneEnd : Subsingleton (D).end) (dim : ∀ F ∈ K.faces, F.card ≤ 3) {j : Bool}
    (pos : P.positive ∈ N.middle.idealSide m j) :
    P.negative ∈ N.middle.idealSide m (!j) := by
  obtain ⟨t, atPos, atNeg⟩ := A.poles_on_opposite_idealSides P N.middle N.poles ambient oneEnd dim δ hyp
    N.trivial_common_period N.meets
  have sign := N.middle.sign_unique_off_poles N.poles ambient dim δ hyp
    (Set.disjoint_left.mp N.apart (mem_insert _ _)) atPos pos
  exact sign ▸ atNeg

end NormalizedAxisCrossing

set_option maxHeartbeats 1200000 in
theorem exists_normalized_axis_crossing {a g : G}
    (A : LocallyShortestAxis v a) (B : LocallyShortestAxis v (MulAut.conj g a)) (P : AxisPoles m a)
    [SimplyConnectedSpace (Presentation.RegularCover v)]
    (ambient : (D).Preconnected) (oneEnd : Subsingleton (D).end) (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    (δ : ℕ) (hyp : Geometry.Rips.FourPoint (Geometry.wordDistance m) δ)
    {p : CutEdge v a A.shore → EdgePosition} (positions : A.positions = p ∘ projectRegularCutEdge v a)
    (trace : B.trace = v.mapTotalSheet (translateIdentity g⁻¹) ⁻¹' A.trace)
    (sides : ∀ j, boundaryAction m δ hyp g '' A.idealSide m j = B.idealSide m j)
    (apart : Disjoint P.points (P.translatedBy δ hyp g).points) (meet : (A.trace ∩ B.trace).Nonempty)
    (s : Bool) (forward : (P.translatedBy δ hyp g).positive ∈ A.idealSide m s) :
    ∃ N : NormalizedAxisCrossing A P δ hyp s,
      (∀ j, N.middle.idealSide m j = B.idealSide m j) ∧
      N.poles.positive = (P.translatedBy δ hyp g).positive ∧
      N.poles.negative = (P.translatedBy δ hyp g).negative := by
  let Q := P.translatedBy δ hyp g
  have off := Set.disjoint_left.mp apart.symm (show Q.positive ∈ Q.points from mem_insert _ _)
  obtain ⟨j, atPos, atNeg⟩ := B.poles_on_opposite_idealSides Q A P ambient oneEnd dim δ hyp
    (Q.trivial_common_period_of_disjoint P δ hyp apart.symm) (inter_comm A.trace B.trace ▸ meet)
  have sign := A.sign_unique_off_poles P ambient dim δ hyp off atPos forward
  have repel : Q.negative ∈ A.idealSide m (!s) := sign ▸ atNeg
  obtain ⟨k, traceH, sidesH, fixed, square, previous⟩ := exists_normalized_square_translate A B P δ hyp
    ambient dim positions trace sides apart s forward repel
  let h := g * a ^ k
  have period : MulAut.conj h a = MulAut.conj g a := by
    change (g * a ^ k) * a * (g * a ^ k)⁻¹ = g * a * g⁻¹
    rw [mul_inv_rev]
    have central : a ^ k * a * (a ^ k)⁻¹ = a := by
      rw [← (Commute.self_zpow a k).eq, mul_assoc, mul_inv_cancel, mul_one]
    calc (g * a ^ k) * a * ((a ^ k)⁻¹ * g⁻¹) =
        g * (a ^ k * a * (a ^ k)⁻¹) * g⁻¹ := by group
      _ = g * a * g⁻¹ := by rw [central]
  obtain ⟨B', trace', sides'⟩ := A.exists_deck_translate δ hyp dim h
  have sameTrace := trace'.trans traceH.symm
  have sameSides (j : Bool) := (sides' j).symm.trans (sidesH j)
  have samePos : (P.translatedBy δ hyp h).positive = Q.positive := fixed _ (mem_insert _ _)
  have sameNeg : (P.translatedBy δ hyp h).negative = Q.negative :=
    fixed _ (mem_insert_of_mem _ (mem_singleton _))
  have pair : (P.translatedBy δ hyp h).points = Q.points := by
    change ({(P.translatedBy δ hyp h).positive, (P.translatedBy δ hyp h).negative} : Set X) =
      {Q.positive, Q.negative}
    rw [samePos, sameNeg]
  refine ⟨⟨h, B', trace', sides', pair.symm ▸ apart, sameTrace.symm ▸ meet,
    samePos.symm ▸ forward, square, ?_⟩, sameSides, samePos, sameNeg⟩
  rw [period]
  exact previous

end WellNestedWordProblem.AnnulusSplitting.Tracks

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.NormalizedAxisCrossing.backward_of_middle_side
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.exists_normalized_axis_crossing
