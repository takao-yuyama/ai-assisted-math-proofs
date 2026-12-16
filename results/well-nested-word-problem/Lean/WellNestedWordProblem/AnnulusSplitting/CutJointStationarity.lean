import WellNestedWordProblem.AnnulusSplitting.CutStationarity
import WNNormalPatternIdealChordVariation

/-! A finite cut admits simultaneous affine perturbations in the
canonical arclength coordinates. At a shortest cut their total length
has zero derivative, and injective velocities separate tied coordinates
for every sufficiently small positive parameter. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set Filter WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron
open WellNestedWordProblem.Geometry.NormalPattern.IdealTriangle WellNestedWordProblem.Geometry.NormalPattern.LiftedCell
open scoped Topology BigOperators

noncomputable section

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusCutJointStationarity {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G : Type} [Fintype V] [DecidableEq V] [Group G]
variable {K : AbstractSimplicialComplex V} {v : Voltage K G} {a : G}
variable {S : Set (V × Geometry.Schreier.Vertex a)}

/-- Move each marker with constant velocity in its fixed side coordinate. -/
def affineCutPositions (p : CutEdge v a S → EdgePosition) (velocity : CutEdge v a S → ℝ)
    (t : ℝ) (e : CutEdge v a S) : EdgePosition :=
  cutCoordinate v a e (positionAtArclength (sideCoordinate (cutCoordinate v a e (p e)) + t * velocity e))

omit [Fintype V] in
@[simp] theorem cutCoordinate_affineCutPositions (p : CutEdge v a S → EdgePosition)
    (velocity : CutEdge v a S → ℝ) (t : ℝ) (e : CutEdge v a S) :
    cutCoordinate v a e (affineCutPositions p velocity t e) =
      positionAtArclength (sideCoordinate (cutCoordinate v a e (p e)) + t * velocity e) :=
  cutCoordinate_cutCoordinate v a e _

omit [Fintype V] in
@[simp] theorem affineCutPositions_zero (p : CutEdge v a S → EdgePosition)
    (velocity : CutEdge v a S → ℝ) : affineCutPositions p velocity 0 = p := by
  funext e
  simp only [affineCutPositions, zero_mul, add_zero, positionAtArclength_sideCoordinate, cutCoordinate_cutCoordinate]

omit [Fintype V] in
/-- Such a perturbation preserves strict order, orders ties by their
velocities, and makes all canonical coordinates distinct. -/
theorem eventually_affineCutPositions_generic
    (cut : FiniteCut (liftedGraph v a) S) (p : CutEdge v a S → EdgePosition)
    (velocity : CutEdge v a S → ℝ) (injective : Function.Injective velocity) :
    ∀ᶠ t in 𝓝[Set.Ioi (0 : ℝ)] 0,
      Function.Injective (fun e => cutCoordinate v a e (affineCutPositions p velocity t e)) ∧
      (∀ e f, cutCoordinate v a e (p e) < cutCoordinate v a f (p f) →
        cutCoordinate v a e (affineCutPositions p velocity t e) <
          cutCoordinate v a f (affineCutPositions p velocity t f)) ∧
      ∀ e f, cutCoordinate v a e (p e) = cutCoordinate v a f (p f) → velocity e < velocity f →
        cutCoordinate v a e (affineCutPositions p velocity t e) <
          cutCoordinate v a f (affineCutPositions p velocity t f) := by
  classical
  let I := CutEdge v a S
  let _ : Finite I := cut.finite_crossingEdges.to_subtype
  let offset (e : I) := sideCoordinate (cutCoordinate v a e (p e))
  let line (e : I) (t : ℝ) := offset e + t * velocity e
  have continuousLine (e : I) : Continuous (line e) := continuous_const.add (continuous_id.mul continuous_const)
  have keepsOrder : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ e f : I, offset e < offset f → line e t < line f t := by
    rw [Filter.eventually_all]
    intro e
    rw [Filter.eventually_all]
    intro f
    by_cases order : offset e < offset f
    · have initial : line e 0 < line f 0 := by simpa only [line, zero_mul, add_zero] using order
      exact ((continuousLine e).continuousAt.eventually_lt (continuousLine f).continuousAt initial).mono
        (fun _ ht _ => ht)
    · exact Filter.Eventually.of_forall fun _ h => (order h).elim
  filter_upwards [keepsOrder.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t stay ht
  have pos : 0 < t := ht
  have ties {e f : I} (eq : offset e = offset f) (lt : velocity e < velocity f) : line e t < line f t :=
    add_lt_add_of_le_of_lt eq.le (mul_lt_mul_of_pos_left lt pos)
  have lift {e f : I} (lt : line e t < line f t) :
      cutCoordinate v a e (affineCutPositions p velocity t e) <
        cutCoordinate v a f (affineCutPositions p velocity t f) := by
    simpa only [cutCoordinate_affineCutPositions] using positionAtArclength_strictMono lt
  refine ⟨?_, fun e f lt => lift (stay e f (sideCoordinate_strictMono lt)), fun e f eq lt => ?_⟩
  · intro e f eq
    by_contra ne
    rcases lt_trichotomy (offset e) (offset f) with lt | same | gt
    · exact (lift (stay e f lt)).ne eq
    · rcases (injective.ne ne).lt_or_gt with dv | dv
      · exact (lift (ties same dv)).ne eq
      · exact (lift (ties same.symm dv)).ne eq.symm
    · exact (lift (stay f e gt)).ne eq.symm
  · exact lift (ties (congrArg sideCoordinate eq) lt)

omit [Fintype V] in
/-- Different edges incident to a face are sent to different sides of
its ideal triangle. -/
theorem idealSide_side_ne_of_edge_ne {f : Cell K 3} {e d : Cell K 2}
    (he : cellIncidence e f) (hd : cellIncidence d f) (different : e ≠ d) :
    (idealSide f e he).side ≠ (idealSide f d hd).side := by
  intro same
  apply different
  let e₀ : f.val := ⟨(edgeFirst e).val, he (edgeFirst e).property⟩
  let e₁ : f.val := ⟨(edgeLast e).val, he (edgeLast e).property⟩
  let d₀ : f.val := ⟨(edgeFirst d).val, hd (edgeFirst d).property⟩
  let d₁ : f.val := ⟨(edgeLast d).val, hd (edgeLast d).property⟩
  have matchPair : ({triangleCorners f e₀, triangleCorners f e₁} : Finset Corner) =
      {triangleCorners f d₀, triangleCorners f d₁} := by
    simpa only [idealSide, DirectedSide.between_first, DirectedSide.between_last] using
      DirectedSide.cornerPair_eq_of_side_eq same
  have base := congrArg (Finset.image (fun c : Corner => ((triangleCorners f).symm c).val)) matchPair
  simp only [Finset.image_insert, Finset.image_singleton, Equiv.symm_apply_apply] at base
  apply Subtype.ext
  rw [edge_eq_endpoints e, edge_eq_endpoints d]
  exact base

/-- Every finite positioned cut has a differentiable length along an
affine family of its arclength coordinates. -/
theorem differentiableAt_cutTotalLength_affine (cut : FiniteCut (liftedGraph v a) S)
    (p : CutEdge v a S → EdgePosition) (velocity : CutEdge v a S → ℝ) (r : ℝ) :
    DifferentiableAt ℝ (fun t => cutTotalLength v a cut (affineCutPositions p velocity t)) r := by
  let I := CutEdge v a S
  let typ := cutNormalType v a S
  let _ : Finite I := cut.finite_crossingEdges.to_subtype
  let _ := (LiftedCell.incidenceCover v (Geometry.Schreier.Vertex a)).finite_germs typ
  let Germs := Germ (LiftIncidence v (Geometry.Schreier.Vertex a)) typ.edge
  let _ := Fintype.ofFinite Germs
  let line (e : I) (t : ℝ) := sideCoordinate (cutCoordinate v a e (p e)) + t * velocity e
  let length (g : Germs) (t : ℝ) :=
    typ.germLength (liftedHyperbolicCost v a) (fun e => cutCoordinate v a e (affineCutPositions p velocity t e)) g
  have chord (g : Germs) : DifferentiableAt ℝ (length g) r := by
    let E := (typ.edge g.vertex).base
    let D := (typ.edge (typ.other g).vertex).base
    have eIn : cellIncidence E g.face.base := g.property.base_subset
    have dIn : cellIncidence D g.face.base := (typ.other_incidence g).base_subset
    have different : E ≠ D := fun h => typ.other_edge g
      (eq_of_same_base_incident (by decide) (typ.other_incidence g) g.property h.symm)
    let s := idealSide g.face.base E eIn
    let t := idealSide g.face.base D dIn
    have expression : length g = fun u =>
        chordLengthAtArclength s t (line g.vertex u, line (typ.other g).vertex u) := by
      funext u
      change hyperbolicCost K g.face.base E D
        (cutCoordinate v a g.vertex (affineCutPositions p velocity u g.vertex),
          cutCoordinate v a (typ.other g).vertex (affineCutPositions p velocity u (typ.other g).vertex)) = _
      rw [hyperbolicCost_of_incident eIn dIn, cutCoordinate_affineCutPositions, cutCoordinate_affineCutPositions]
      rfl
    have diffLine (e : I) : DifferentiableAt ℝ (line e) r :=
      ((differentiableAt_const _).add (differentiableAt_id.mul (differentiableAt_const _)))
    rw [expression]
    exact (differentiableAt_chordLengthAtArclength (idealSide_side_ne_of_edge_ne eIn dIn different) _).comp r
      ((diffLine g.vertex).prodMk (diffLine (typ.other g).vertex))
  change DifferentiableAt ℝ (fun t => (∑ g : Germs, length g t) / 2) r
  exact (DifferentiableAt.fun_sum (fun g _ => chord g)).div_const 2

/-- The entire period has zero first variation under simultaneous
affine motion of any finite set of cut markers. -/
theorem ShortestCut.hasDerivAt_affine_length_zero (m : ShortestCut v a S) (velocity : CutEdge v a S → ℝ) :
    HasDerivAt (fun t => cutTotalLength v a m.cut (affineCutPositions m.positions velocity t)) 0 0 := by
  let length (t : ℝ) := cutTotalLength v a m.cut (affineCutPositions m.positions velocity t)
  have least : IsLocalMin length 0 := Filter.Eventually.of_forall fun t => by
    change cutTotalLength v a m.cut (affineCutPositions m.positions velocity 0) ≤ _
    rw [affineCutPositions_zero]
    exact m.shortest S m.cut _ rfl
  have diff : DifferentiableAt ℝ length 0 := differentiableAt_cutTotalLength_affine m.cut m.positions velocity 0
  have slope := diff.hasDerivAt
  rw [least.deriv_eq_zero] at slope
  exact slope

/-- For a contact with a positive exchange derivative, the local saving
outweighs the change in the shortest cut's period length, with any
linear margin below that derivative. -/
theorem ShortestCut.eventually_chord_exchange_saving_gt_affine_cost
    (m : ShortestCut v a S) (velocity : CutEdge v a S → ℝ)
    {s left right : DirectedSide} (leftSide : s.side ≠ left.side) (rightSide : s.side ≠ right.side)
    {x y u w : ℝ → ℝ} {dx dy du dw margin : ℝ}
    (hx : HasDerivAt x dx 0) (hy : HasDerivAt y dy 0) (hu : HasDerivAt u du 0)
    (hw : HasDerivAt w dw 0) (contact : x 0 = y 0)
    (smaller : margin < (dx - dy) *
      (deriv (fun z => chordLengthAtArclength s left (z, u 0)) (x 0) -
        deriv (fun z => chordLengthAtArclength s right (z, w 0)) (x 0))) :
    ∀ᶠ t in 𝓝[Set.Ioi (0 : ℝ)] 0,
      (cutTotalLength v a m.cut (affineCutPositions m.positions velocity t) -
          cutTotalLength v a m.cut m.positions) + margin * t <
        (chordLengthAtArclength s left (x t, u t) + chordLengthAtArclength s right (y t, w t)) -
          (chordLengthAtArclength s left (y t, u t) + chordLengthAtArclength s right (x t, w t)) := by
  have exchange := hasDerivAt_chord_exchange leftSide rightSide hx hy hu hw contact
  have zero :
      (chordLengthAtArclength s left (x 0, u 0) + chordLengthAtArclength s right (y 0, w 0)) -
        (chordLengthAtArclength s left (y 0, u 0) + chordLengthAtArclength s right (x 0, w 0)) = 0 := by
    rw [contact, sub_self]
  simpa only [affineCutPositions_zero, sub_zero] using
    eventually_linear_saving_gt_stationary_cost exchange (m.hasDerivAt_affine_length_zero velocity) zero smaller

omit [Fintype V] in
/-- The arclength coordinate in the fixed orientation of an edge. -/
def cutArclength (p : CutEdge v a S → EdgePosition) (e : CutEdge v a S) : ℝ :=
  sideCoordinate (cutCoordinate v a e (p e))

omit [Fintype V] in
@[simp] theorem cutArclength_affineCutPositions (p : CutEdge v a S → EdgePosition)
    (velocity : CutEdge v a S → ℝ) (t : ℝ) (e : CutEdge v a S) :
    cutArclength (affineCutPositions p velocity t) e = cutArclength p e + t * velocity e := by
  simp only [cutArclength, cutCoordinate_affineCutPositions, sideCoordinate_positionAtArclength]

/-- For two distinct periodic markers at the same point on an edge, with
different far endpoints, affine motion can make the coordinates generic
and the local exchange saving larger than the increase in period length. -/
theorem ShortestCut.exists_affine_perturbation_with_contact_saving
    (m : ShortestCut v a S) (eA eB fA fB : CutEdge v a S) (markers : eA ≠ eB)
    {s left right : DirectedSide} (leftSide : s.side ≠ left.side) (rightSide : s.side ≠ right.side)
    (near : cutArclength m.positions eA = cutArclength m.positions eB)
    (far : left.pointAtArclength (cutArclength m.positions fA) ≠
      right.pointAtArclength (cutArclength m.positions fB)) :
    ∃ (velocity : CutEdge v a S → ℝ) (margin : ℝ), Function.Injective velocity ∧ 0 < margin ∧
      ∀ᶠ t in 𝓝[Set.Ioi (0 : ℝ)] 0,
        let p := affineCutPositions m.positions velocity t
        let ar := cutArclength p
        Function.Injective (fun e => cutCoordinate v a e (p e)) ∧
        (cutTotalLength v a m.cut p - cutTotalLength v a m.cut m.positions) + margin * t <
          (chordLengthAtArclength s left (ar eA, ar fA) + chordLengthAtArclength s right (ar eB, ar fB)) -
            (chordLengthAtArclength s left (ar eB, ar fA) + chordLengthAtArclength s right (ar eA, ar fB)) := by
  classical
  let I := CutEdge v a S
  let _ : Finite I := m.cut.finite_crossingEdges.to_subtype
  let _ : Fintype I := Fintype.ofFinite I
  let offset := cutArclength m.positions
  let leftSlope := deriv (fun z => chordLengthAtArclength s left (z, offset fA)) (offset eA)
  let rightSlope := deriv (fun z => chordLengthAtArclength s right (z, offset fB)) (offset eA)
  have slopeNe : leftSlope ≠ rightSlope :=
    chord_derivatives_ne_of_distinct_far_endpoints leftSide rightSide _ _ _ far
  let numbering : I → ℝ := fun i => ((Fintype.equivFin I i).val : ℝ)
  have numberingInj : Function.Injective numbering := by
    intro i j h
    apply (Fintype.equivFin I).injective
    apply Fin.ext
    change ((Fintype.equivFin I i).val : ℝ) = ((Fintype.equivFin I j).val : ℝ) at h
    exact_mod_cast h
  have rateNe : numbering eA ≠ numbering eB := numberingInj.ne markers
  obtain ⟨velocity, injective, positive⟩ :
      ∃ velocity : I → ℝ, Function.Injective velocity ∧
        0 < (velocity eA - velocity eB) * (leftSlope - rightSlope) := by
    rcases slopeNe.lt_or_gt with orderSlope | orderSlope <;>
      rcases rateNe.lt_or_gt with orderRate | orderRate
    · exact ⟨numbering, numberingInj, mul_pos_of_neg_of_neg (sub_neg.mpr orderRate) (sub_neg.mpr orderSlope)⟩
    · exact ⟨fun i => -numbering i, neg_injective.comp numberingInj,
        mul_pos_of_neg_of_neg (sub_neg.mpr (neg_lt_neg orderRate)) (sub_neg.mpr orderSlope)⟩
    · exact ⟨fun i => -numbering i, neg_injective.comp numberingInj,
        mul_pos (sub_pos.mpr (neg_lt_neg orderRate)) (sub_pos.mpr orderSlope)⟩
    · exact ⟨numbering, numberingInj, mul_pos (sub_pos.mpr orderRate) (sub_pos.mpr orderSlope)⟩
  let margin := (velocity eA - velocity eB) * (leftSlope - rightSlope) / 2
  let line (e : I) (t : ℝ) := offset e + t * velocity e
  have start (e : I) : line e 0 = offset e := by simp [line]
  have slope (e : I) : HasDerivAt (line e) (velocity e) 0 := by
    simpa only [line, id_eq, one_mul, zero_add] using
      (hasDerivAt_const (0 : ℝ) (offset e)).fun_add ((hasDerivAt_id 0).mul_const (velocity e))
  have contact : line eA 0 = line eB 0 := by simpa only [start] using near
  have smaller : margin < (velocity eA - velocity eB) *
      (deriv (fun z => chordLengthAtArclength s left (z, line fA 0)) (line eA 0) -
        deriv (fun z => chordLengthAtArclength s right (z, line fB 0)) (line eA 0)) := by
    simp only [start]
    exact half_lt_self positive
  refine ⟨velocity, margin, injective, half_pos positive, ?_⟩
  filter_upwards [eventually_affineCutPositions_generic m.cut m.positions velocity injective,
    m.eventually_chord_exchange_saving_gt_affine_cost velocity leftSide rightSide
      (slope eA) (slope eB) (slope fA) (slope fB) contact smaller] with t generic saving
  exact ⟨generic.1, by simpa only [cutArclength_affineCutPositions, line] using saving⟩


end

end WellNestedWordProblem.AnnulusSplitting.Tracks

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.eventually_affineCutPositions_generic
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.ShortestCut.hasDerivAt_affine_length_zero
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.ShortestCut.eventually_chord_exchange_saving_gt_affine_cost
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.ShortestCut.exists_affine_perturbation_with_contact_saving
