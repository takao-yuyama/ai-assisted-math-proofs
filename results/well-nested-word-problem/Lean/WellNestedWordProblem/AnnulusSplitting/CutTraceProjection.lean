import WellNestedWordProblem.AnnulusSplitting.GeodesicSheetMap
import WellNestedWordProblem.AnnulusSplitting.CutTrackIntersection
import WellNestedWordProblem.AnnulusSplitting.LiftedTrack
import WellNestedWordProblem.AnnulusSplitting.PowerCoverComplexity

/-! A positioned cut pulls back along an equivariant map of cyclic
coset covers, with the inside-to-outside position on each crossed edge. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusCutTraceProjection {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

noncomputable section

variable {V G : Type} [DecidableEq V] [Group G] {K : AbstractSimplicialComplex V}
variable (v : Voltage K G) {a b : G} {S : Set (V × Geometry.Schreier.Vertex a)}
variable (φ : Geometry.Schreier.Vertex b → Geometry.Schreier.Vertex a)
variable (action : ∀ (k : G) (x : Geometry.Schreier.Vertex b), φ (Voltage.rightAct k x) = Voltage.rightAct k (φ x))

local notation "π" => (fun x : V × Geometry.Schreier.Vertex b => (Prod.fst x,φ (Prod.snd x)))
local notation "U" => (π ⁻¹' S)

def mapSheetCutEdge (e : CutEdge v b U) : CutEdge v a S :=
  ⟨(π e.val.1,π e.val.2), ⟨e.property.1.1,
    (action _ _).symm.trans (congrArg φ e.property.1.2)⟩,e.property.2⟩

local notation "E" => mapSheetCutEdge v φ action
local notation "s" => cutNormalType v b U
local notation "r" => cutNormalType v a S

theorem mapSheet_cutEdgeCell (e : CutEdge v b U) :
    (cutEdgeCell v b U e).mapSheet φ action = cutEdgeCell v a S (E e) := by
  have same : (cutEdgeCell v b U e).base = (cutEdgeCell v a S (E e)).base := by
    apply Subtype.ext
    rw [cutEdgeCell_vertices,cutEdgeCell_vertices]
    rfl
  have left := (cutEdgeEnds v b U e).1
  have right := (cutEdgeEnds v a S (E e)).1
  exact LiftedCell.eq_of_base_and_sheet same left.member right.member
    ((congrArg φ left.sheet).trans right.sheet.symm)

theorem cutCoordinate_mapSheet (e : CutEdge v b U) (q : EdgePosition) :
    cutCoordinate v b e q = cutCoordinate v a (E e) q := by
  have base : (cutEdgeCell v b U e).base = (cutEdgeCell v a S (E e)).base :=
    congrArg LiftedCell.base (mapSheet_cutEdgeCell v φ action e)
  unfold cutCoordinate
  rw [base]
  rfl

/-- Each cut germ projects to the germ of the corresponding cut in the lower cover. -/
private def mapCutGerm (g : Germ (LiftIncidence v (Geometry.Schreier.Vertex b)) (s).edge) :
    Germ (LiftIncidence v (Geometry.Schreier.Vertex a)) (r).edge := by
  refine ⟨(E g.vertex,g.face.mapSheet φ action),?_⟩
  change (cutEdgeCell v a S (E g.vertex)).Incidence (g.face.mapSheet φ action)
  rw [← mapSheet_cutEdgeCell v φ action]
  exact LiftedCell.mapSheet_incidence φ action g.property

private theorem mapCutGerm_other (g : Germ (LiftIncidence v (Geometry.Schreier.Vertex b)) (s).edge) :
    ((r).other (mapCutGerm v φ action g)).vertex = E ((s).other g).vertex := by
  let h := mapCutGerm v φ action g
  let j := mapCutGerm v φ action ((s).other g)
  have face : j.face = h.face := congrArg (LiftedCell.mapSheet φ action) ((s).other_face g)
  have incident : ((r).edge j.vertex).Incidence h.face := face ▸ j.property
  have different : j.vertex ≠ h.vertex := by
    intro same
    apply (s).other_edge g
    apply LiftedCell.eq_of_same_base_incident (by decide) ((s).other_incidence g) g.property
    have cells := congrArg (r).edge same
    change cutEdgeCell v a S (E ((s).other g).vertex) = cutEdgeCell v a S (E g.vertex) at cells
    rw [← mapSheet_cutEdgeCell v φ action,← mapSheet_cutEdgeCell v φ action] at cells
    exact congrArg (fun c : CoverCell v a 2 => c.base) cells
  exact cutEdge_unique_other v a S h.property ((r).other_incidence h) incident
    (fun equal => (r).other_edge h (congrArg (r).edge equal)) different

theorem mapSheetCutEdge_surjective (onto : Function.Surjective φ) :
    Function.Surjective (show CutEdge v b U → CutEdge v a S from E) := by
  intro e
  obtain ⟨x,hx⟩ := onto e.val.1.2
  let y := Voltage.rightAct (v.value e.val.1.1 e.val.2.1) x
  have hy : φ y = e.val.2.2 := by
    change φ (Voltage.rightAct _ x) = _
    rw [action,hx]
    exact e.property.1.2
  have first : π (e.val.1.1,x) = e.val.1 := Prod.ext rfl hx
  have last : π (e.val.2.1,y) = e.val.2 := Prod.ext rfl hy
  let d : CutEdge v b U := by
    refine ⟨((e.val.1.1,x),(e.val.2.1,y)),⟨e.property.1.1,rfl⟩,?_,?_⟩
    · change π (e.val.1.1,x) ∈ S
      exact first.symm ▸ e.property.2.1
    · change π (e.val.2.1,y) ∉ S
      exact last.symm ▸ e.property.2.2
  exact ⟨d,Subtype.ext (Prod.ext first last)⟩

include action in
theorem arcGraph_preconnected_of_surjective_sheetMap (onto : Function.Surjective φ)
    (connected : (s).arcGraph.Preconnected) : (r).arcGraph.Preconnected := by
  let f : (s).arcGraph →g (r).arcGraph :=
    { toFun := E
      map_rel' := fun ⟨g,first,last⟩ => ⟨mapCutGerm v φ action g,congrArg E first,
        (mapCutGerm_other v φ action g).trans (congrArg E last)⟩ }
  exact connected.map f (mapSheetCutEdge_surjective v φ action onto)

/-- A marked edge downstairs has a cut edge on every lift of its simplex. -/
private theorem exists_cutEdge_of_mapped_cell (e : CutEdge v a S) (c : CoverCell v b 2)
    (projects : c.mapSheet φ action = cutEdgeCell v a S e) :
    ∃ d : CutEdge v b U, cutEdgeCell v b U d = c ∧ E d = e := by
  have first := (cutEdgeEnds v a S e).1
  have last := (cutEdgeEnds v a S e).2
  have first' : (c.mapSheet φ action).HasVertex e.val.1 := projects.symm ▸ first
  have last' : (c.mapSheet φ action).HasVertex e.val.2 := projects.symm ▸ last
  let i : c.base.val := ⟨e.val.1.1,first'.member⟩
  let j : c.base.val := ⟨e.val.2.1,last'.member⟩
  have v₁ : π (liftedCellVertex v b c i) = e.val.1 := Prod.ext rfl first'.sheet
  have v₂ : π (liftedCellVertex v b c j) = e.val.2 := Prod.ext rfl last'.sheet
  have adj := liftedCellVertex_adj v b (f := c) (i := i) (j := j)
    (fun eq => e.property.1.1.ne (congrArg Subtype.val eq))
  let d : CutEdge v b U := by
    refine ⟨(liftedCellVertex v b c i,liftedCellVertex v b c j),adj,?_,?_⟩
    · change π (liftedCellVertex v b c i) ∈ S
      exact v₁.symm ▸ e.property.2.1
    · change π (liftedCellVertex v b c j) ∉ S
      exact v₂.symm ▸ e.property.2.2
  have edge : E d = e := Subtype.ext (Prod.ext v₁ v₂)
  have base : (cutEdgeCell v b U d).base = c.base :=
    (congrArg LiftedCell.base (mapSheet_cutEdgeCell v φ action d)).trans
      ((congrArg (fun t => (cutEdgeCell v a S t).base) edge).trans
        (congrArg LiftedCell.base projects.symm))
  have start := (cutEdgeEnds v b U d).1
  exact ⟨d,LiftedCell.eq_of_base_and_sheet base start.member i.property start.sheet,edge⟩

private theorem exists_cutGerm_of_mapped_cell
    (h : Germ (LiftIncidence v (Geometry.Schreier.Vertex a)) (r).edge) (c : CoverCell v b 3)
    (projects : c.mapSheet φ action = h.face) :
    ∃ g : Germ (LiftIncidence v (Geometry.Schreier.Vertex b)) (s).edge, g.face = c ∧ mapCutGerm v φ action g = h := by
  have inc : (cutEdgeCell v a S h.vertex).Incidence (c.mapSheet φ action) := projects.symm ▸ h.property
  obtain ⟨l,inc',maps⟩ := LiftedCell.exists_incident_preimage φ action inc
  obtain ⟨d,cell,edge⟩ := exists_cutEdge_of_mapped_cell v φ action h.vertex l maps
  let g : Germ (LiftIncidence v (Geometry.Schreier.Vertex b)) (s).edge := by
    refine ⟨(d,c),?_⟩
    change (cutEdgeCell v b U d).Incidence c
    exact cell.symm ▸ inc'
  exact ⟨g,rfl,Subtype.ext (Prod.ext edge projects)⟩

variable [Fintype V]

private theorem exists_lift_realization {k : ℕ} (c : CoverCell v a k) (positive : 0 < k)
    (q : simplex c.base.val) (z : CosetCover v b) (maps : v.mapTotalSheet φ z = c.realization positive q) :
    ∃ d : CoverCell v b k, ∃ t : simplex d.base.val,
      d.mapSheet φ action = c ∧ d.realization positive t = z := by
  obtain ⟨i,active⟩ := exists_positive K z.1
  have base : z.1 = (c.realization positive q).1 := congrArg (fun x : CosetCover v a => x.1) maps
  have member := mem_face_of_openStar (base ▸ active) q.property
  let d := LiftedCell.atSheet v c.base ⟨i,member⟩ (v.sheetAt z i)
  have root := LiftedCell.atSheet_root v c.base ⟨i,member⟩ (v.sheetAt z i)
  have shift : φ (v.sheetAt z i) = c.sheet ⟨i,member⟩ := by
    rw [← v.sheetAt_mapTotalSheet φ action,maps]
    exact c.sheetAt_realization positive q ⟨i,member⟩
  have projects : d.mapSheet φ action = c :=
    LiftedCell.eq_of_base_and_sheet rfl member member ((congrArg φ root).trans shift)
  have hit : d.realization positive q = z :=
    v.eq_of_base_and_sheet (base ▸ active) base.symm ((d.sheetAt_realization positive q ⟨i,member⟩).trans root)
  exact ⟨d,q,projects,hit⟩

private theorem eq_on_realization {k : ℕ} (c : CoverCell v b k) (positive : 0 < k)
    {x y : CosetCover v b} (hx : x ∈ range (c.realization positive))
    (hy : y ∈ range (c.realization positive))
    (eq : v.mapTotalSheet φ x = v.mapTotalSheet φ y) : x = y := by
  obtain ⟨q,rfl⟩ := hx
  obtain ⟨t,rfl⟩ := hy
  have same : q = t := Subtype.ext (congrArg (fun z : CosetCover v a => z.1.val) eq)
  rw [same]

variable (p : CutEdge v a S → EdgePosition)

local notation "P" => projectivePositions (fun e => cutCoordinate v a e (p e))
local notation "Q" => projectivePositions (fun e => cutCoordinate v b e ((p ∘ E) e))

private theorem mapCutVertex_position (e : CutEdge v b U) :
    v.mapTotalSheet φ ((s).realizeVertex Q e) = (r).realizeVertex P (E e) := by
  have position : Q e = P (E e) :=
    congrArg (projectivePositions (fun t : EdgePosition => t)) (cutCoordinate_mapSheet v φ action e (p (E e)))
  unfold NormalType.realizeVertex
  rw [v.mapTotalSheet_realization φ action,position]
  let t : unitInterval := ⟨(P (E e)).val,(P (E e)).property.1.le,(P (E e)).property.2.le⟩
  exact congrArg (fun c : CoverCell v a 2 => c.realization (by decide) (edgeParameter c.base t))
    (mapSheet_cutEdgeCell v φ action e)

private theorem mapCutGerm_position
    (g : Germ (LiftIncidence v (Geometry.Schreier.Vertex b)) (s).edge) (t : unitInterval) :
    v.mapTotalSheet φ ((s).realizeArc Q g t) = (r).realizeArc P (mapCutGerm v φ action g) t := by
  let i := LiftedCell.sheetIncidenceCover φ action v
  rw [NormalType.mapTotalSheet_realizeArc φ action]
  apply (i.project s).realizeArc_eq_of_face_and_endpoints Q P (i.germEquiv s g)
    (mapCutGerm v φ action g) rfl
  · exact (NormalType.mapTotalSheet_realizeVertex φ action s Q g.vertex).symm.trans
      (mapCutVertex_position v φ action p g.vertex)
  · rw [IncidenceCover.project_other, mapCutGerm_other v φ action]
    exact (NormalType.mapTotalSheet_realizeVertex φ action s Q ((s).other g).vertex).symm.trans
      (mapCutVertex_position v φ action p ((s).other g).vertex)

/-- The image of an upstairs cut germ preserves its face and the
affine parameter of its entire positioned arc. -/
theorem exists_project_cutGerm_realizeArc
    (g : Germ (LiftIncidence v (Geometry.Schreier.Vertex b)) (s).edge) :
    ∃ h : Germ (LiftIncidence v (Geometry.Schreier.Vertex a)) (r).edge,
      h.face = g.face.mapSheet φ action ∧
      ∀ t : unitInterval, v.mapTotalSheet φ ((s).realizeArc Q g t) = (r).realizeArc P h t :=
  ⟨mapCutGerm v φ action g, rfl, mapCutGerm_position v φ action p g⟩

/-- A downstairs oriented arc has an upstairs arc lift with the same
projective parameters, including both endpoints. -/
theorem exists_lift_cutGerm_realizeArc (onto : Function.Surjective φ)
    (g : Germ (LiftIncidence v (Geometry.Schreier.Vertex a)) (r).edge) :
    ∃ h : Germ (LiftIncidence v (Geometry.Schreier.Vertex b)) (s).edge,
      ∀ t : unitInterval, v.mapTotalSheet φ ((s).realizeArc Q h t) = (r).realizeArc P g t := by
  obtain ⟨i, inFace⟩ := Finset.card_pos.mp (show 0 < g.face.base.val.card by
    rw [g.face.base.property.2]; decide)
  let root : g.face.base.val := ⟨i, inFace⟩
  obtain ⟨sheet, projectsSheet⟩ := onto (g.face.sheet root)
  let f := LiftedCell.atSheet v g.face.base root sheet
  have projects : f.mapSheet φ action = g.face := by
    apply LiftedCell.eq_of_base_and_sheet (c := f.mapSheet φ action) (d := g.face) rfl inFace inFace
    change φ (f.sheet root) = g.face.sheet root
    rw [show f.sheet root = sheet from LiftedCell.atSheet_root v g.face.base root sheet]
    exact projectsSheet
  obtain ⟨h, _, lifts⟩ := exists_cutGerm_of_mapped_cell v φ action g f projects
  exact ⟨h, fun t => (mapCutGerm_position v φ action p h t).trans
    (congrArg (fun j => (r).realizeArc P j t) lifts)⟩

/-- The full inverse image of a geodesic trace is the trace of its
lifted cut with its lifted edge parameters. -/
theorem cutGeodesicTrace_mapSheet_preimage :
    v.mapTotalSheet φ ⁻¹' cutGeodesicTrace v a p = cutGeodesicTrace v b (p ∘ E) := by
  rw [cutGeodesicTrace_eq_projective_trace,cutGeodesicTrace_eq_projective_trace]
  ext z
  change v.mapTotalSheet φ z ∈ (r).trace P ↔ z ∈ (s).trace Q
  constructor
  · rintro (⟨e,hit⟩ | ⟨h,t,inside,hit⟩)
    · have atEdge : (r).realizeVertex P e ∈ range ((cutEdgeCell v a S e).realization (by decide)) :=
        ⟨_,rfl⟩
      obtain ⟨q,hq⟩ := atEdge
      obtain ⟨c,t,projects,lifts⟩ := exists_lift_realization v φ action (cutEdgeCell v a S e)
        (by decide) q z (hit.symm.trans hq.symm)
      obtain ⟨d,cell,edge⟩ := exists_cutEdge_of_mapped_cell v φ action e c projects
      refine Or.inl ⟨d,eq_on_realization v φ c (by decide) ?_ ⟨t,lifts⟩ ?_⟩
      · exact cell ▸ (show (s).realizeVertex Q d ∈ range ((cutEdgeCell v b U d).realization (by decide)) from ⟨_,rfl⟩)
      · rw [mapCutVertex_position v φ action,edge,hit]
    · obtain ⟨q,hq⟩ := (r).realizeArc_mem_realization P h rfl t
      obtain ⟨c,u,projects,lifts⟩ := exists_lift_realization v φ action h.face
        (by decide) q z (hit.symm.trans hq.symm)
      obtain ⟨g,face,projectsGerm⟩ := exists_cutGerm_of_mapped_cell v φ action h c projects
      refine Or.inr ⟨g,t,inside,eq_on_realization v φ c (by decide)
        ((s).realizeArc_mem_realization Q g face t) ⟨u,lifts⟩ ?_⟩
      rw [mapCutGerm_position v φ action,projectsGerm,hit]
  · rintro (⟨e,rfl⟩ | ⟨g,t,inside,rfl⟩)
    · exact Or.inl ⟨E e,(mapCutVertex_position v φ action p e).symm⟩
    · exact Or.inr ⟨mapCutGerm v φ action g,t,inside,(mapCutGerm_position v φ action p g t).symm⟩

end

section CyclicCovers

variable {V G : Type} [Fintype V] [DecidableEq V] [Group G] {K : AbstractSimplicialComplex V}
variable (v : Voltage K G) (a : G) {S : Set (V × Geometry.Schreier.Vertex a)}

theorem cutGeodesicTrace_preimage_identity (p : CutEdge v a S → EdgePosition) :
    v.mapTotalSheet (identityCosetToCoset a) ⁻¹' cutGeodesicTrace v a p =
      cutGeodesicTrace v 1 (p ∘ projectRegularCutEdge v a) :=
  cutGeodesicTrace_mapSheet_preimage v (identityCosetToCoset a) (identityCosetToCoset_equivariant a) p

theorem cutGeodesicTrace_preimage_power (n : ℕ) (p : CutEdge v a S → EdgePosition) :
    v.mapTotalSheet (powerCosetToCoset a n) ⁻¹' cutGeodesicTrace v a p =
      cutGeodesicTrace v (a^n) (powerCutPositions v a n p) :=
  cutGeodesicTrace_mapSheet_preimage v (powerCosetToCoset a n) (powerCosetToCoset_equivariant a n) p

end CyclicCovers
end WellNestedWordProblem.AnnulusSplitting.Tracks

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.cutGeodesicTrace_mapSheet_preimage
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.cutGeodesicTrace_preimage_identity
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.cutGeodesicTrace_preimage_power
