import WellNestedWordProblem.AnnulusSplitting.PatternSwitch
import WNNormalPatternIdealProjective

/-! Relate affine normal arcs in a lifted face to the chords in its ideal
triangle chart. A transverse crossing in those coordinates contradicts
minimality whenever exchanging the mates preserves normality and
coorientation. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set WNExternal.OpenAI.Polyhedron WellNestedWordProblem.Geometry.NormalPattern NormalType
open scoped UpperHalfPlane

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusProjectiveCrossing {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

noncomputable section

open WellNestedWordProblem.Geometry.NormalPattern.IdealTriangle (Corner)
open WellNestedWordProblem.Geometry.NormalPattern.IdealTriangle.Projective

variable {V G P : Type} [Fintype V] [DecidableEq V] [Group G]
variable {K : AbstractSimplicialComplex V} {v : Voltage K G} {a : G}
variable {s : NormalType (LiftIncidence v (Geometry.Schreier.Vertex a)) P}

/-- Positions of the endpoints in the affine realization of the
projective triangle. -/
def projectivePositions (p : P → EdgePosition) : P → EdgePosition :=
  fun i => ⟨sideParameter (p i).val,sideParameter_mem (p i).property⟩

/-- Read the barycentric coordinates in the order of the chosen ideal chart. -/
def faceCoordinates (f : Cell K 3) (p : V → ℝ) : Coordinates :=
  (p ((triangleCorners f).symm Corner.zero).val,
    p ((triangleCorners f).symm Corner.one).val,
    p ((triangleCorners f).symm Corner.infinity).val)

omit [DecidableEq V] in
private theorem faceCoordinates_vertex (f : Cell K 3) (i : f.val) :
    faceCoordinates f (vertex K i.val).val = corner (triangleCorners f i) := by
  classical
  have value (c : Corner) :
      (vertex K i.val).val ((triangleCorners f).symm c).val =
        if triangleCorners f i = c then 1 else 0 := by
    have eq : ((triangleCorners f).symm c).val = i.val ↔ triangleCorners f i = c := by
      constructor
      · intro h
        rw [← (Subtype.ext h : (triangleCorners f).symm c = i),Equiv.apply_symm_apply]
      · intro h
        rw [← h,Equiv.symm_apply_apply]
    simp [vertex,Pi.single_apply,eq]
  unfold faceCoordinates
  rw [value,value,value]
  cases triangleCorners f i <;> simp [corner]

theorem edgeParameter_coord (e : Cell K 2) (t : unitInterval) (i : V) :
    (edgeParameter e t).val i =
      (1 - t.val) * (vertex K (edgeFirst e).val).val i +
        t.val * (vertex K (edgeLast e).val).val i := by
  change (simplexPath (faceVertex (K := K) (edgeFirst e).property)
    (faceVertex (K := K) (edgeLast e).property) t).val i = _
  rw [simplexPath_val,AffineMap.lineMap_apply_module]
  rfl

theorem faceCoordinates_edgeParameter (f : Cell K 3) (e : Cell K 2)
    (inc : cellIncidence e f) (t : unitInterval) :
    faceCoordinates f (edgeParameter e t).val =
      blend t.val (corner ((idealSide f e inc).first)) (corner ((idealSide f e inc).last)) := by
  let i : f.val := ⟨(edgeFirst e).val,inc (edgeFirst e).property⟩
  let j : f.val := ⟨(edgeLast e).val,inc (edgeLast e).property⟩
  simp only [idealSide,IdealTriangle.DirectedSide.between_first,IdealTriangle.DirectedSide.between_last]
  change faceCoordinates f (edgeParameter e t).val =
    blend t.val (corner (triangleCorners f i)) (corner (triangleCorners f j))
  rw [← faceCoordinates_vertex f i,← faceCoordinates_vertex f j]
  exact Prod.ext (edgeParameter_coord e t _) (Prod.ext (edgeParameter_coord e t _) (edgeParameter_coord e t _))

omit [Fintype V] in
private theorem idealSide_endpoints_ne (f : Cell K 3) (e : Cell K 2) (inc : cellIncidence e f) :
    (idealSide f e inc).first ≠ (idealSide f e inc).last := by
  simp only [idealSide,IdealTriangle.DirectedSide.between_first,IdealTriangle.DirectedSide.between_last]
  exact fun h => edgeFirst_ne_edgeLast e (congrArg (fun x : f.val => x.val) ((triangleCorners f).injective h))

omit [Fintype V] in
theorem idealPoint_inTriangle (p : P → EdgePosition) (g : Germ (LiftIncidence v (Geometry.Schreier.Vertex a)) s.edge) :
    InTriangle (coordinates (idealPoint s p g)) :=
  directed_side_mem _ _ (idealSide_endpoints_ne _ _ _)

theorem idealPoint_coordinates (p : P → EdgePosition)
    (g : Germ (LiftIncidence v (Geometry.Schreier.Vertex a)) s.edge) :
    coordinates (idealPoint s p g) =
      faceCoordinates g.face.base (s.realizeVertex (projectivePositions p) g.vertex).1.val := by
  let e := (s.edge g.vertex).base
  let inc : cellIncidence e g.face.base := LiftedCell.Incidence.base_subset g.property
  let t : unitInterval := ⟨_,(projectivePositions p g.vertex).property.1.le,
    (projectivePositions p g.vertex).property.2.le⟩
  change coordinates ((idealSide g.face.base e inc).point (p g.vertex)) =
    faceCoordinates g.face.base (edgeParameter e t).val
  rw [directed_side_coordinates,faceCoordinates_edgeParameter g.face.base e inc t]
  rfl

theorem realizeArc_faceCoordinates (p : P → EdgePosition)
    (g : Germ (LiftIncidence v (Geometry.Schreier.Vertex a)) s.edge) (t : unitInterval) :
    faceCoordinates g.face.base (s.realizeArc p g t).1.val =
      blend t.val (faceCoordinates g.face.base (s.realizeVertex p g.vertex).1.val)
        (faceCoordinates g.face.base (s.realizeVertex p (s.other g).vertex).1.val) :=
  Prod.ext (s.realizeArc_coord p g t _) (Prod.ext (s.realizeArc_coord p g t _) (s.realizeArc_coord p g t _))

theorem realizeArc_projective_coordinates (p : P → EdgePosition)
    (g : Germ (LiftIncidence v (Geometry.Schreier.Vertex a)) s.edge) (t : unitInterval) :
    faceCoordinates g.face.base (s.realizeArc (projectivePositions p) g t).1.val =
      blend t.val (coordinates (idealPoint s p g)) (coordinates (idealPoint s p (s.other g))) := by
  have second := idealPoint_coordinates p (s.other g)
  rw [s.other_face g] at second
  rw [realizeArc_faceCoordinates,idealPoint_coordinates p g,second]

/-- A transverse intersection of affine arcs at the projected positions
gives a common point of the original hyperbolic segments. -/
theorem exists_ideal_crossing_of_realizeArc_eq (p : P → EdgePosition)
    (g h : Germ (LiftIncidence v (Geometry.Schreier.Vertex a)) s.edge) (same : g.face = h.face)
    {t u : unitInterval} (t_inside : t.val ∈ Ioo 0 1)
    (hit : s.realizeArc (projectivePositions p) g t = s.realizeArc (projectivePositions p) h u)
    (transverse : determinant (coordinates (idealPoint s p g)) (coordinates (idealPoint s p (s.other g)))
      (coordinates (idealPoint s p (s.other h))) ≠ 0) :
    ∃ z : ℍ, dist (idealPoint s p g) (idealPoint s p (s.other g)) =
        dist (idealPoint s p g) z + dist z (idealPoint s p (s.other g)) ∧
      dist (idealPoint s p h) (idealPoint s p (s.other h)) =
        dist (idealPoint s p h) z + dist z (idealPoint s p (s.other h)) ∧
      IdealTriangle.NoncollinearAt (idealPoint s p g) z (idealPoint s p (s.other h)) := by
  have coords := congrArg (fun x : CosetCover v a => faceCoordinates g.face.base x.1.val) hit
  have second := realizeArc_projective_coordinates p h u
  rw [← same] at second
  rw [realizeArc_projective_coordinates p g t,second] at coords
  exact exists_crossing_of_blend _ _ _ _ (idealPoint_inTriangle p g) (idealPoint_inTriangle p (s.other g))
    t_inside u.property coords transverse

/-- A least-length edge-essential pattern excludes a transverse
intersection whenever the exchange of the two arcs is cooriented and normal. -/
theorem no_projective_crossing_of_hyperbolic_minimality {n : ℕ}
    {s : NormalType (LiftIncidence v (Geometry.Schreier.Vertex a)) (Fin n)} {sign : Fin n → V → ℤ}
    (S : ArcSwitch s) (p : Positions n) (orient : S.pattern.Coorientation sign)
    (essential : EdgeEssential (liftedGraph v a) (s.signedEdgeCrossing sign))
    (shortest : ∀ (r : NormalType (LiftIncidence v (Geometry.Schreier.Vertex a)) (Fin n)) (q : Positions n),
      EssentialForEdgePaths v a r →
        hyperbolicLength K n ((LiftedCell.incidenceCover v (Geometry.Schreier.Vertex a)).project s) p ≤
          hyperbolicLength K n ((LiftedCell.incidenceCover v (Geometry.Schreier.Vertex a)).project r) q)
    {t u : unitInterval} (t_inside : t.val ∈ Ioo 0 1)
    (transverse : determinant (coordinates (idealPoint s p S.first))
      (coordinates (idealPoint s p (s.other S.first))) (coordinates (idealPoint s p (s.other S.second))) ≠ 0) :
    s.realizeArc (projectivePositions p) S.first t ≠ s.realizeArc (projectivePositions p) S.second u := by
  intro hit
  obtain ⟨z,first,second,turn⟩ := exists_ideal_crossing_of_realizeArc_eq p _ _ S.same_face t_inside hit transverse
  exact no_noncollinear_switch_of_hyperbolic_minimality S p orient essential shortest z first second turn

/-- If two germs in a face start on the same edge, exchanging their
partners keeps both new arcs normal. -/
def sameEdgeSwitch (g h : Germ (LiftIncidence v (Geometry.Schreier.Vertex a)) s.edge)
    (different : g ≠ h) (same_face : g.face = h.face)
    (same_edge : s.edge g.vertex = s.edge h.vertex) : ArcSwitch s where
  first := g
  second := h
  different := different
  separate := fun eq => s.other_edge g ((congrArg (fun j => s.edge j.vertex) eq).trans same_edge.symm)
  same_face := same_face
  first_edges := fun eq => s.other_edge h (eq.trans same_edge)
  second_edges := fun eq => s.other_edge g (eq.trans same_edge.symm)

omit [Fintype V] in
/-- Agreement at the first vertex of the common edge is sufficient for
coorientation after exchanging the partners. -/
theorem sameEdgeSwitch_coorientation {sign : P → V → ℤ} (orient : s.Coorientation sign)
    (g h : Germ (LiftIncidence v (Geometry.Schreier.Vertex a)) s.edge) (different : g ≠ h)
    (same_face : g.face = h.face) (same_edge : s.edge g.vertex = s.edge h.vertex)
    (agree : sign g.vertex (edgeFirst (s.edge g.vertex).base).val =
      sign h.vertex (edgeFirst (s.edge g.vertex).base).val) :
    (sameEdgeSwitch g h different same_face same_edge).pattern.Coorientation sign := by
  let first := edgeFirst (s.edge g.vertex).base
  have agreeAll {i : V} (member : i ∈ (s.edge g.vertex).base.val) : sign g.vertex i = sign h.vertex i := by
    by_cases equal : i = first.val
    · exact equal ▸ agree
    · have first_h : first.val ∈ (s.edge h.vertex).base.val := same_edge ▸ first.property
      have member_h : i ∈ (s.edge h.vertex).base.val := same_edge ▸ member
      rw [orient.reverse g.vertex first.property member (Ne.symm equal),
        orient.reverse h.vertex first_h member_h (Ne.symm equal),agree]
  apply (sameEdgeSwitch g h different same_face same_edge).coorientation orient
  · intro i hg hh
    exact (agreeAll hg).trans (orient.across h (same_edge ▸ hg) hh)
  · intro i hh hg
    exact (agreeAll (same_edge.symm ▸ hh)).symm.trans (orient.across g (same_edge.symm ▸ hh) hg)

/-- A transverse crossing between equally cooriented germs from the
same edge is incompatible with least length. -/
theorem no_sameEdge_cooriented_crossing_of_hyperbolic_minimality {n : ℕ}
    {s : NormalType (LiftIncidence v (Geometry.Schreier.Vertex a)) (Fin n)} {sign : Fin n → V → ℤ}
    (g h : Germ (LiftIncidence v (Geometry.Schreier.Vertex a)) s.edge) (different : g ≠ h)
    (same_face : g.face = h.face) (same_edge : s.edge g.vertex = s.edge h.vertex)
    (orient : s.Coorientation sign)
    (agree : sign g.vertex (edgeFirst (s.edge g.vertex).base).val =
      sign h.vertex (edgeFirst (s.edge g.vertex).base).val)
    (p : Positions n) (essential : EdgeEssential (liftedGraph v a) (s.signedEdgeCrossing sign))
    (shortest : ∀ (r : NormalType (LiftIncidence v (Geometry.Schreier.Vertex a)) (Fin n)) (q : Positions n),
      EssentialForEdgePaths v a r →
        hyperbolicLength K n ((LiftedCell.incidenceCover v (Geometry.Schreier.Vertex a)).project s) p ≤
          hyperbolicLength K n ((LiftedCell.incidenceCover v (Geometry.Schreier.Vertex a)).project r) q)
    {t u : unitInterval} (t_inside : t.val ∈ Ioo 0 1)
    (transverse : determinant (coordinates (idealPoint s p g))
      (coordinates (idealPoint s p (s.other g))) (coordinates (idealPoint s p (s.other h))) ≠ 0) :
    s.realizeArc (projectivePositions p) g t ≠ s.realizeArc (projectivePositions p) h u := by
  let S := sameEdgeSwitch g h different same_face same_edge
  exact no_projective_crossing_of_hyperbolic_minimality S p
    (sameEdgeSwitch_coorientation orient g h different same_face same_edge agree) essential shortest
    t_inside transverse

end

end WellNestedWordProblem.AnnulusSplitting.Tracks
