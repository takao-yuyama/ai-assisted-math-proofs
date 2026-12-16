import WellNestedWordProblem.AnnulusSplitting.OrientedCutPositions
import WNNormalPatternMarkedDescent

/-! The length of a cut in a lifted triangle is the length of its
single normal arc, or zero for a monochromatic face. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set WellNestedWordProblem.Geometry.NormalPattern WellNestedWordProblem.GraphEnds WNExternal.OpenAI.Polyhedron
open WellNestedWordProblem.Geometry.NormalPattern.IdealTriangle

noncomputable section

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusCutFaceLength {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G : Type} [DecidableEq V] [Group G] {K : AbstractSimplicialComplex V}
variable (v : Voltage K G) (a : G) (S : Set (V × Geometry.Schreier.Vertex a))

abbrev liftedHyperbolicCost : LocalLength (CoverCell v a 2) (CoverCell v a 3) :=
  fun f e d => hyperbolicCost K f.base e.base d.base

/-- A crossed face has just the two orientations of its arc germ. -/
theorem cutGerm_eq_or_other_of_same_face
    (g h : Germ (LiftIncidence v (Geometry.Schreier.Vertex a)) (cutNormalType v a S).edge)
    (face : h.face = g.face) : h = g ∨ h = (cutNormalType v a S).other g := by
  let s := cutNormalType v a S
  by_cases same : h.vertex = g.vertex
  · exact Or.inl (Subtype.ext (Prod.ext same face))
  · have different : (s.other g).vertex ≠ g.vertex := fun eq => s.other_edge g (congrArg s.edge eq)
    have incident : (cutEdgeCell v a S h.vertex).Incidence g.face := by
      rw [← face]
      exact h.property
    have partner := cutEdge_unique_other v a S g.property incident
      (s.other_incidence g) same different
    exact Or.inr (Subtype.ext (Prod.ext partner (face.trans (s.other_face g).symm)))

/-- The arc length in one lifted triangle, with each position supplied
in the direction from the inside vertex to the outside vertex. -/
def cutFaceLength (p : CutEdge v a S → EdgePosition) (f : CoverCell v a 3) : ℝ := by
  classical
  exact if cut : ∃ e : CutEdge v a S, (cutEdgeCell v a S e).Incidence f then
    (cutNormalType v a S).germLength (liftedHyperbolicCost v a) (fun e => cutCoordinate v a e (p e))
      ⟨(cut.choose,f),cut.choose_spec⟩
  else 0

theorem cutFaceLength_eq_germ (p : CutEdge v a S → EdgePosition)
    (g : Germ (LiftIncidence v (Geometry.Schreier.Vertex a)) (cutNormalType v a S).edge) :
    cutFaceLength v a S p g.face =
      (cutNormalType v a S).germLength (liftedHyperbolicCost v a)
        (fun e => cutCoordinate v a e (p e)) g := by
  classical
  let s := cutNormalType v a S
  have present : ∃ e : CutEdge v a S, (cutEdgeCell v a S e).Incidence g.face :=
    ⟨g.vertex,g.property⟩
  let h : Germ (LiftIncidence v (Geometry.Schreier.Vertex a)) s.edge :=
    ⟨(present.choose,g.face),present.choose_spec⟩
  change (if cut : ∃ e : CutEdge v a S, (cutEdgeCell v a S e).Incidence g.face then
    s.germLength _ _ ⟨(cut.choose,g.face),cut.choose_spec⟩ else 0) = s.germLength _ _ g
  rw [dite_eq_left present]
  change s.germLength _ _ h = s.germLength _ _ g
  rcases cutGerm_eq_or_other_of_same_face v a S g h rfl with same | other
  · rw [same]
  · rw [other]
    exact s.germLength_other _ _ (fun f e d x y => hyperbolicCost_symm f.base e.base d.base x y) g

theorem cutFaceLength_eq_zero_of_no_crossing (p : CutEdge v a S → EdgePosition)
    (f : CoverCell v a 3) (uniform : ∀ i j : f.base.val,
      liftedCellVertex v a f i ∈ S ↔ liftedCellVertex v a f j ∈ S) :
    cutFaceLength v a S p f = 0 := by
  have absent : ¬ ∃ e : CutEdge v a S, (cutEdgeCell v a S e).Incidence f := by
    rintro ⟨e,inc⟩
    obtain ⟨i,j,hi,hj⟩ := (cutEdgeCell_incident_iff v a S).1 inc
    exact e.property.2.2 (hj ▸ (uniform i j).mp (hi.symm ▸ e.property.2.1))
  simp [cutFaceLength,absent]

private theorem liftedCellVertex_injective {f : CoverCell v a 3} :
    Function.Injective (liftedCellVertex v a f) :=
  fun _ _ h => Subtype.ext (congrArg Prod.fst h)

/-- Compute the unique arc length using any two distinct crossed sides
of the face and the endpoints in their cut directions. -/
theorem cutFaceLength_eq_dist (p : CutEdge v a S → EdgePosition) {f : CoverCell v a 3}
    {i j k l : f.base.val} (hi : liftedCellVertex v a f i ∈ S)
    (hj : liftedCellVertex v a f j ∉ S) (hk : liftedCellVertex v a f k ∈ S)
    (hl : liftedCellVertex v a f l ∉ S) (different : (i,j) ≠ (k,l)) :
    let Q (i j : f.base.val) (different : i ≠ j) :=
      DirectedSide.between (triangleCorners f.base i) (triangleCorners f.base j)
        (fun eq => different ((triangleCorners f.base).injective eq))
    dist ((Q i j (fun eq => hj (eq ▸ hi))).point (p (faceCrossingEdge v a S hi hj)))
        ((Q k l (fun eq => hl (eq ▸ hk))).point (p (faceCrossingEdge v a S hk hl))) =
      cutFaceLength v a S p f := by
  dsimp only
  let e := faceCrossingEdge v a S hi hj
  let d := faceCrossingEdge v a S hk hl
  let s := cutNormalType v a S
  have ei := faceCrossingEdge_incident v a S hi hj
  have di := faceCrossingEdge_incident v a S hk hl
  let g : Germ (LiftIncidence v (Geometry.Schreier.Vertex a)) s.edge := ⟨(e,f),ei⟩
  have not_equal : d ≠ e := by
    intro hit
    have pair := congrArg Subtype.val hit
    change (liftedCellVertex v a f k,liftedCellVertex v a f l) =
      (liftedCellVertex v a f i,liftedCellVertex v a f j) at pair
    exact different (Prod.ext ((liftedCellVertex_injective v a (congrArg Prod.fst pair)).symm)
      ((liftedCellVertex_injective v a (congrArg Prod.snd pair)).symm))
  have eq : (s.other g).vertex = d :=
    (cutEdge_unique_other v a S ei di (s.other_incidence g) not_equal
      (fun hit => s.other_edge g (congrArg s.edge hit))).symm
  change _ = cutFaceLength v a S p g.face
  rw [cutFaceLength_eq_germ]
  change _ = hyperbolicCost K f.base (cutEdgeCell v a S e).base
    (cutEdgeCell v a S (s.other g).vertex).base
    (cutCoordinate v a e (p e),cutCoordinate v a (s.other g).vertex (p (s.other g).vertex))
  rw [eq,hyperbolicCost_of_incident ei.base_subset di.base_subset]
  have ij : i ≠ j := fun h => hj (h ▸ hi)
  have kl : k ≠ l := fun h => hl (h ▸ hk)
  exact (congrArg₂ dist
    (idealSide_point_in_cut_direction v a (e := e) (i := i) (j := j) ei rfl rfl ij (p e))
    (idealSide_point_in_cut_direction v a (e := d) (i := k) (j := l) di rfl rfl kl (p d))).symm

/-- Projecting the sheets of a triangle preserves its cut length if the
vertex colours and positions on crossed sides agree. -/
theorem cutFaceLength_mapSheet {b : G} {T : Set (V × Geometry.Schreier.Vertex b)}
    (π : Geometry.Schreier.Vertex a → Geometry.Schreier.Vertex b)
    (equivariant : ∀ (g : G) (x : Geometry.Schreier.Vertex a),
      π (Voltage.rightAct g x) = Voltage.rightAct g (π x))
    (p : CutEdge v a S → EdgePosition) (q : CutEdge v b T → EdgePosition) (f : CoverCell v a 3)
    (colours : ∀ i : f.base.val,
      liftedCellVertex v a f i ∈ S ↔ liftedCellVertex v b (f.mapSheet π equivariant) i ∈ T)
    (positions : ∀ {i j : f.base.val} (hi : liftedCellVertex v a f i ∈ S)
      (hj : liftedCellVertex v a f j ∉ S), p (faceCrossingEdge v a S hi hj) =
        q (faceCrossingEdge v b T ((colours i).mp hi) (mt (colours j).mpr hj))) :
    cutFaceLength v a S p f = cutFaceLength v b T q (f.mapSheet π equivariant) := by
  classical
  by_cases present : ∃ e : CutEdge v a S, (cutEdgeCell v a S e).Incidence f
  · obtain ⟨e,inc⟩ := present
    let s := cutNormalType v a S
    let g : Germ (LiftIncidence v (Geometry.Schreier.Vertex a)) s.edge := ⟨(e,f),inc⟩
    let d := (s.other g).vertex
    obtain ⟨i,j,ih,jh⟩ := (cutEdgeCell_incident_iff v a S).1 inc
    obtain ⟨k,l,kh,lh⟩ := (cutEdgeCell_incident_iff v a S).1 (s.other_incidence g)
    have hi : liftedCellVertex v a f i ∈ S := ih.symm ▸ e.property.2.1
    have hj : liftedCellVertex v a f j ∉ S := jh.symm ▸ e.property.2.2
    have hk : liftedCellVertex v a f k ∈ S := kh.symm ▸ d.property.2.1
    have hl : liftedCellVertex v a f l ∉ S := lh.symm ▸ d.property.2.2
    have different : (i,j) ≠ (k,l) := by
      intro hit
      have ei : e = faceCrossingEdge v a S hi hj := (Subtype.ext (Prod.ext ih jh)).symm
      have di : d = faceCrossingEdge v a S hk hl := (Subtype.ext (Prod.ext kh lh)).symm
      have value : e = d := by
        rw [ei,di]
        apply Subtype.ext
        simp only [faceCrossingEdge_val]
        exact congrArg (fun x : f.base.val × f.base.val =>
          (liftedCellVertex v a f x.1,liftedCellVertex v a f x.2)) hit
      exact s.other_edge g (congrArg s.edge value.symm)
    rw [← cutFaceLength_eq_dist v a S p hi hj hk hl different,
      ← cutFaceLength_eq_dist v b T q ((colours i).mp hi) (mt (colours j).mpr hj)
        ((colours k).mp hk) (mt (colours l).mpr hl) different,
      positions hi hj,positions hk hl]
    rfl
  · have absent : ¬ ∃ e : CutEdge v b T, (cutEdgeCell v b T e).Incidence (f.mapSheet π equivariant) := by
      rintro ⟨d,inc⟩
      obtain ⟨i,j,ih,jh⟩ := (cutEdgeCell_incident_iff v b T).1 inc
      have hi : liftedCellVertex v a f i ∈ S := (colours i).mpr (ih.symm ▸ d.property.2.1)
      have hj : liftedCellVertex v a f j ∉ S := mt (colours j).mp (jh.symm ▸ d.property.2.2)
      exact present ⟨faceCrossingEdge v a S hi hj,faceCrossingEdge_incident v a S hi hj⟩
    simp [cutFaceLength,present,absent]

/-- The length in a face depends only on the colours of its vertices
and the positions on its crossed sides. -/
theorem cutFaceLength_congr_colors {T : Set (V × Geometry.Schreier.Vertex a)}
    (p : CutEdge v a S → EdgePosition) (q : CutEdge v a T → EdgePosition) (f : CoverCell v a 3)
    (colours : ∀ i : f.base.val, liftedCellVertex v a f i ∈ S ↔ liftedCellVertex v a f i ∈ T)
    (positions : ∀ {i j : f.base.val} (hi : liftedCellVertex v a f i ∈ S)
      (hj : liftedCellVertex v a f j ∉ S), p (faceCrossingEdge v a S hi hj) =
        q (faceCrossingEdge v a T ((colours i).mp hi) (mt (colours j).mpr hj))) :
    cutFaceLength v a S p f = cutFaceLength v a T q f :=
  cutFaceLength_mapSheet v a S id (fun _ _ => rfl) p q f colours positions

/-- Two cuts have the same vertex colours and edge positions in a face. -/
structure CutFaceAgreement {T : Set (V × Geometry.Schreier.Vertex a)}
    (p : CutEdge v a S → EdgePosition) (q : CutEdge v a T → EdgePosition) (f : CoverCell v a 3) : Prop where
  colors : ∀ i : f.base.val, liftedCellVertex v a f i ∈ S ↔ liftedCellVertex v a f i ∈ T
  positions : ∀ {i j : f.base.val} (hi : liftedCellVertex v a f i ∈ S)
    (hj : liftedCellVertex v a f j ∉ S), p (faceCrossingEdge v a S hi hj) =
      q (faceCrossingEdge v a T ((colors i).mp hi) (mt (colors j).mpr hj))

theorem CutFaceAgreement.length_eq {T : Set (V × Geometry.Schreier.Vertex a)}
    {p : CutEdge v a S → EdgePosition} {q : CutEdge v a T → EdgePosition} {f : CoverCell v a 3}
    (same : CutFaceAgreement v a S p q f) : cutFaceLength v a S p f = cutFaceLength v a T q f :=
  cutFaceLength_congr_colors v a S p q f same.colors same.positions

end
end WellNestedWordProblem.AnnulusSplitting.Tracks

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.cutFaceLength_eq_dist
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.cutFaceLength_congr_colors
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.cutFaceLength_mapSheet
