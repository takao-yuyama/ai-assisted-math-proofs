import WNNormalPatternRealization
import WNNormalPatternVertexLink
import WellNestedWordProblem.AnnulusSplitting.TrackSegments
import Mathlib.SetTheory.Cardinal.Finite

/-! Read the combinatorial type of the cut's half-level from the crossed
edges and the lifted triangles. In each mixed triangle there are precisely
two crossing edges, so their germs pair without a choice of geometry. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set WellNestedWordProblem.Geometry.NormalPattern WellNestedWordProblem.GraphEnds WNExternal.OpenAI.Polyhedron

noncomputable section

variable {V G : Type} [DecidableEq V] [Group G]
variable {K : AbstractSimplicialComplex V} (v : Voltage K G) (a : G)

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusCutNormalPattern : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

abbrev CoverCell (k : ℕ) := LiftedCell v (Geometry.Schreier.Vertex a) k

private def vertexOnCell {k : ℕ} (c : CoverCell v a k) (i : c.base.val) :
    V × Geometry.Schreier.Vertex a := (i.val, c.sheet i)

private theorem adj_vertexOnCell {k : ℕ} (c : CoverCell v a k) {i j : c.base.val}
    (different : i ≠ j) : (liftedGraph v a).Adj (vertexOnCell v a c i) (vertexOnCell v a c j) := by
  refine ⟨⟨fun h => different (Subtype.ext h), ?_⟩, (c.coherent i j).symm⟩
  apply (K.isRelLowerSet_faces c.base.property.1).2 _ (by simp)
  intro d hd
  rcases Finset.mem_insert.mp hd with rfl | hd
  · exact i.property
  · obtain rfl := Finset.mem_singleton.mp hd
    exact j.property

private def graphEdgeCell {x y : V × Geometry.Schreier.Vertex a} (edge : (liftedGraph v a).Adj x y) :
    CoverCell v a 2 :=
  let base : Cell K 2 := ⟨{x.1,y.1}, edge.1.2, Finset.card_pair edge.1.ne⟩
  LiftedCell.atSheet v base ⟨x.1, by simp [base]⟩ x.2

private theorem graphEdgeCell_left {x y : V × Geometry.Schreier.Vertex a} (edge : (liftedGraph v a).Adj x y)
    (hx : x.1 ∈ (graphEdgeCell v a edge).base.val) :
    (graphEdgeCell v a edge).sheet ⟨x.1,hx⟩ = x.2 := by
  change Voltage.rightAct (v.value x.1 x.1) x.2 = x.2
  rw [v.self, Voltage.rightAct_one]

private theorem graphEdgeCell_right {x y : V × Geometry.Schreier.Vertex a} (edge : (liftedGraph v a).Adj x y)
    (hy : y.1 ∈ (graphEdgeCell v a edge).base.val) :
    (graphEdgeCell v a edge).sheet ⟨y.1,hy⟩ = y.2 :=
  edge.2

/-- The lifted simplicial edge underlying an adjacency in the cover graph. -/
abbrev liftedGraphEdgeCell {x y : V × Geometry.Schreier.Vertex a} (edge : (liftedGraph v a).Adj x y) :
    CoverCell v a 2 := graphEdgeCell v a edge

theorem liftedGraphEdgeCell_ends {x y : V × Geometry.Schreier.Vertex a} (edge : (liftedGraph v a).Adj x y) :
    (liftedGraphEdgeCell v a edge).HasVertex x ∧ (liftedGraphEdgeCell v a edge).HasVertex y := by
  have hx : x.1 ∈ (liftedGraphEdgeCell v a edge).base.val := by change x.1 ∈ ({x.1,y.1} : Finset V); simp
  have hy : y.1 ∈ (liftedGraphEdgeCell v a edge).base.val := by change y.1 ∈ ({x.1,y.1} : Finset V); simp
  exact ⟨⟨hx,graphEdgeCell_left v a edge hx⟩,⟨hy,graphEdgeCell_right v a edge hy⟩⟩

private theorem graphEdgeCell_incidence_iff {x y : V × Geometry.Schreier.Vertex a}
    (edge : (liftedGraph v a).Adj x y) (f : CoverCell v a 3) :
    (graphEdgeCell v a edge).Incidence f ↔
      ∃ i j : f.base.val, vertexOnCell v a f i = x ∧ vertexOnCell v a f j = y := by
  let c := graphEdgeCell v a edge
  have hx : x.1 ∈ c.base.val := by simp [c, graphEdgeCell, LiftedCell.atSheet]
  have hy : y.1 ∈ c.base.val := by simp [c, graphEdgeCell, LiftedCell.atSheet]
  constructor
  · intro inc
    exact ⟨⟨x.1, inc.base_subset hx⟩, ⟨y.1, inc.base_subset hy⟩,
      Prod.ext rfl ((inc.sheet_eq ⟨x.1,hx⟩).trans (graphEdgeCell_left v a edge hx)),
      Prod.ext rfl ((inc.sheet_eq ⟨y.1,hy⟩).trans (graphEdgeCell_right v a edge hy))⟩
  · rintro ⟨i, j, hi, hj⟩
    have xi : i.val = x.1 := congrArg Prod.fst hi
    have yj : j.val = y.1 := congrArg Prod.fst hj
    have subset : c.base.val ⊆ f.base.val := by
      intro z hz
      change z ∈ ({x.1,y.1} : Finset V) at hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact xi ▸ i.property
      · obtain rfl := Finset.mem_singleton.mp hz
        exact yj ▸ j.property
    refine ⟨subset, fun z => ?_⟩
    have zs : z.val ∈ ({x.1,y.1} : Finset V) := z.property
    rcases Finset.mem_insert.mp zs with left | right
    · have zEq : z = ⟨x.1,hx⟩ := Subtype.ext left
      have liftEq : (⟨z.val, subset z.property⟩ : f.base.val) = i := Subtype.ext (left.trans xi.symm)
      rw [liftEq, zEq]
      exact (congrArg Prod.snd hi).trans (graphEdgeCell_left v a edge hx).symm
    · have right := Finset.mem_singleton.mp right
      have zEq : z = ⟨y.1,hy⟩ := Subtype.ext right
      have liftEq : (⟨z.val, subset z.property⟩ : f.base.val) = j := Subtype.ext (right.trans yj.symm)
      rw [liftEq, zEq]
      exact (congrArg Prod.snd hj).trans (graphEdgeCell_right v a edge hy).symm

variable (S : Set (V × Geometry.Schreier.Vertex a))

/-- The lifted edge containing the cut midpoint. -/
def cutEdgeCell (p : CutEdge v a S) : CoverCell v a 2 := graphEdgeCell v a p.property.1

private abbrev FaceCut (f : CoverCell v a 3) :=
  {p : CutEdge v a S // (cutEdgeCell v a S p).Incidence f}

private abbrev Inside (f : CoverCell v a 3) := {i : f.base.val // vertexOnCell v a f i ∈ S}
private abbrev Outside (f : CoverCell v a 3) := {i : f.base.val // vertexOnCell v a f i ∉ S}

private def fromColoredPair (f : CoverCell v a 3) (q : Inside v a S f × Outside v a S f) :
    FaceCut v a S f := by
  have different : q.1.val ≠ q.2.val := fun eq => q.2.property (eq ▸ q.1.property)
  let adj := adj_vertexOnCell v a f different
  exact ⟨⟨(vertexOnCell v a f q.1.val, vertexOnCell v a f q.2.val), adj,
    q.1.property, q.2.property⟩,
    (graphEdgeCell_incidence_iff v a adj f).mpr ⟨q.1.val,q.2.val,rfl,rfl⟩⟩

/-- A vertex of a lifted cell with its sheet. -/
abbrev liftedCellVertex {k : ℕ} (f : CoverCell v a k) (i : f.base.val) :
    V × Geometry.Schreier.Vertex a :=
  vertexOnCell v a f i

theorem liftedCellVertex_adj {k : ℕ} {f : CoverCell v a k} {i j : f.base.val} (different : i ≠ j) :
    (liftedGraph v a).Adj (liftedCellVertex v a f i) (liftedCellVertex v a f j) :=
  adj_vertexOnCell v a f different

theorem cutEdgeCell_vertices (e : CutEdge v a S) :
    (cutEdgeCell v a S e).base.val = {e.val.1.1,e.val.2.1} := rfl

theorem cutEdgeCell_incident_iff {e : CutEdge v a S} {f : CoverCell v a 3} :
    (cutEdgeCell v a S e).Incidence f ↔
      ∃ i j : f.base.val, liftedCellVertex v a f i = e.val.1 ∧ liftedCellVertex v a f j = e.val.2 :=
  graphEdgeCell_incidence_iff v a e.property.1 f

/-- A cut edge of a face with its inside endpoint listed first. -/
def faceCrossingEdge {f : CoverCell v a 3} {i j : f.base.val}
    (hi : liftedCellVertex v a f i ∈ S) (hj : liftedCellVertex v a f j ∉ S) :
    CutEdge v a S :=
  (fromColoredPair v a S f (⟨i,hi⟩,⟨j,hj⟩)).val

@[simp] theorem faceCrossingEdge_val {f : CoverCell v a 3} {i j : f.base.val}
    (hi : liftedCellVertex v a f i ∈ S) (hj : liftedCellVertex v a f j ∉ S) :
    (faceCrossingEdge v a S hi hj).val = (liftedCellVertex v a f i,liftedCellVertex v a f j) := rfl

theorem faceCrossingEdge_incident {f : CoverCell v a 3} {i j : f.base.val}
    (hi : liftedCellVertex v a f i ∈ S) (hj : liftedCellVertex v a f j ∉ S) :
    (cutEdgeCell v a S (faceCrossingEdge v a S hi hj)).Incidence f :=
  (fromColoredPair v a S f (⟨i,hi⟩,⟨j,hj⟩)).property

private noncomputable def coloredPairEquiv (f : CoverCell v a 3) :
    Inside v a S f × Outside v a S f ≃ FaceCut v a S f :=
  Equiv.ofBijective (fromColoredPair v a S f) (by
    constructor
    · intro u w eq
      apply Prod.ext
      · exact Subtype.ext (Subtype.ext (congrArg (fun c : FaceCut v a S f => c.val.val.1.1) eq))
      · exact Subtype.ext (Subtype.ext (congrArg (fun c : FaceCut v a S f => c.val.val.2.1) eq))
    · intro g
      obtain ⟨x,y,hx,hy⟩ := (graphEdgeCell_incidence_iff v a g.val.property.1 f).mp g.property
      exact ⟨(⟨x, hx.symm ▸ g.val.property.2.1⟩, ⟨y, hy.symm ▸ g.val.property.2.2⟩),
        Subtype.ext (Subtype.ext (Prod.ext hx hy))⟩)

private theorem card_faceCut {f : CoverCell v a 3} (p : FaceCut v a S f) :
    Nat.card (FaceCut v a S f) = 2 := by
  classical
  let q := (coloredPairEquiv v a S f).symm p
  have inPos : 0 < Fintype.card (Inside v a S f) := Fintype.card_pos_iff.mpr ⟨q.1⟩
  have outPos : 0 < Fintype.card (Outside v a S f) := Fintype.card_pos_iff.mpr ⟨q.2⟩
  have vertices : Fintype.card f.base.val = 3 := (Fintype.card_coe f.base.val).trans f.base.property.2
  have outCard := Fintype.card_subtype_compl (fun i : f.base.val => vertexOnCell v a f i ∈ S)
  change Fintype.card (Outside v a S f) = Fintype.card f.base.val - Fintype.card (Inside v a S f) at outCard
  rw [vertices] at outCard
  rw [← Nat.card_congr (coloredPairEquiv v a S f), Nat.card_eq_fintype_card, Fintype.card_prod]
  have cases : Fintype.card (Inside v a S f) = 1 ∨ Fintype.card (Inside v a S f) = 2 := by omega
  rcases cases with h | h <;> rw [h, outCard, h]

private theorem faceCut_eq_of_base {f : CoverCell v a 3} {p q : FaceCut v a S f}
    (same : (cutEdgeCell v a S p.val).base = (cutEdgeCell v a S q.val).base) : p = q := by
  obtain ⟨x, y, hx, hy⟩ := (graphEdgeCell_incidence_iff v a p.val.property.1 f).mp p.property
  obtain ⟨u, w, hu, hw⟩ := (graphEdgeCell_incidence_iff v a q.val.property.1 f).mp q.property
  have faceSides := congrArg Subtype.val same
  change ({p.val.val.1.1,p.val.val.2.1} : Finset V) = {q.val.val.1.1,q.val.val.2.1} at faceSides
  rw [← congrArg Prod.fst hx, ← congrArg Prod.fst hy,
    ← congrArg Prod.fst hu, ← congrArg Prod.fst hw] at faceSides
  change ({x.val,y.val} : Finset V) = {u.val,w.val} at faceSides
  have xIn : vertexOnCell v a f x ∈ S := hx.symm ▸ p.val.property.2.1
  have yOut : vertexOnCell v a f y ∉ S := hy.symm ▸ p.val.property.2.2
  have uIn : vertexOnCell v a f u ∈ S := hu.symm ▸ q.val.property.2.1
  have wOut : vertexOnCell v a f w ∉ S := hw.symm ▸ q.val.property.2.2
  have first : x = u := by
    have member : x.val ∈ ({u.val,w.val} : Finset V) := by rw [← faceSides]; simp
    rcases Finset.mem_insert.mp member with left | right
    · exact Subtype.ext left
    · have eq : x = w := Subtype.ext (Finset.mem_singleton.mp right)
      exact (wOut (eq ▸ xIn)).elim
  have last : y = w := by
    have member : y.val ∈ ({u.val,w.val} : Finset V) := by rw [← faceSides]; simp
    rcases Finset.mem_insert.mp member with left | right
    · have eq : y = u := Subtype.ext left
      exact (yOut (eq.symm ▸ uIn)).elim
    · exact Subtype.ext (Finset.mem_singleton.mp right)
  exact Subtype.ext (Subtype.ext (Prod.ext
    (hx.symm.trans ((congrArg (vertexOnCell v a f) first).trans hu))
    (hy.symm.trans ((congrArg (vertexOnCell v a f) last).trans hw))))

private theorem existsUnique_otherFaceCut {f : CoverCell v a 3} (p : FaceCut v a S f) :
    ∃! q : FaceCut v a S f, q ≠ p := by
  classical
  let _ : Fintype (FaceCut v a S f) := Fintype.ofEquiv _ (coloredPairEquiv v a S f)
  have card : Fintype.card (FaceCut v a S f) = 2 := Nat.card_eq_fintype_card.symm.trans (card_faceCut v a S p)
  have one : Fintype.card {q : FaceCut v a S f // q = p} = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨⟨p,rfl⟩, fun q => Subtype.ext q.property⟩
  have other : Fintype.card {q : FaceCut v a S f // q ≠ p} = 1 := by
    rw [Fintype.card_subtype_compl (fun q : FaceCut v a S f => q = p), card, one]
  obtain ⟨q,hq⟩ := Fintype.card_eq_one_iff.mp other
  exact ⟨q.val, q.property, fun w hw => congrArg Subtype.val (hq ⟨w,hw⟩)⟩

/-- A mixed triangle has just one other cut edge once one of its cut
edges has been specified. -/
theorem cutEdge_unique_other {f : CoverCell v a 3} {p q r : CutEdge v a S}
    (hp : (cutEdgeCell v a S p).Incidence f) (hq : (cutEdgeCell v a S q).Incidence f)
    (hr : (cutEdgeCell v a S r).Incidence f) (different_q : q ≠ p) (different_r : r ≠ p) :
    q = r := by
  let ex := existsUnique_otherFaceCut v a S (f := f) ⟨p,hp⟩
  have same := ex.unique (y₁ := ⟨q,hq⟩) (y₂ := ⟨r,hr⟩)
    (fun h => different_q (congrArg Subtype.val h)) (fun h => different_r (congrArg Subtype.val h))
  exact congrArg Subtype.val same

private theorem common_face_of_cutEdges_at_vertex {x y z : V × Geometry.Schreier.Vertex a}
    (xy : (liftedGraph v a).Adj x y) (xz : (liftedGraph v a).Adj x z) (yz : (liftedGraph v a).Adj y z)
    (face : ({x,y,z} : Set (V × Geometry.Schreier.Vertex a)) ∈ liftedTriangles v a) :
    ∃ f : CoverCell v a 3,
      (graphEdgeCell v a xy).Incidence f ∧ (graphEdgeCell v a xz).Incidence f ∧
      (graphEdgeCell v a xy.symm).Incidence f ∧ (graphEdgeCell v a xz.symm).Incidence f := by
  let cell : Cell K 3 := ⟨{x.1,y.1,z.1},projected_triangle v a face,by
    rw [Finset.card_insert_of_notMem (by simp [xy.1.ne,xz.1.ne]),Finset.card_pair yz.1.ne]⟩
  let i : cell.val := ⟨x.1,by simp [cell]⟩
  let j : cell.val := ⟨y.1,by simp [cell]⟩
  let k : cell.val := ⟨z.1,by simp [cell]⟩
  let f := LiftedCell.atSheet v cell i x.2
  have hx : vertexOnCell v a f i = x := Prod.ext rfl (LiftedCell.atSheet_root v cell i x.2)
  have hy : vertexOnCell v a f j = y := Prod.ext rfl xy.2
  have hz : vertexOnCell v a f k = z := Prod.ext rfl xz.2
  exact ⟨f,(graphEdgeCell_incidence_iff v a xy f).mpr ⟨i,j,hx,hy⟩,
    (graphEdgeCell_incidence_iff v a xz f).mpr ⟨i,k,hx,hz⟩,
    (graphEdgeCell_incidence_iff v a xy.symm f).mpr ⟨j,i,hy,hx⟩,
    (graphEdgeCell_incidence_iff v a xz.symm f).mpr ⟨k,i,hz,hx⟩⟩

/-- Adjacent cut midpoints have incident lifted edges in one triangle. -/
theorem exists_common_face_of_midpoint_adj {p q : CutEdge v a S}
    (adj : (midpointGraph v a S).Adj p q) :
    ∃ f : CoverCell v a 3, (cutEdgeCell v a S p).Incidence f ∧ (cutEdgeCell v a S q).Incidence f := by
  rcases adj with ⟨same,other,tri⟩ | ⟨same,other,tri⟩
  · have right : (liftedGraph v a).Adj p.val.1 q.val.2 := same ▸ q.property.1
    obtain ⟨f,hp,hq,_,_⟩ := common_face_of_cutEdges_at_vertex v a p.property.1 right other tri
    refine ⟨f,hp,?_⟩
    have both := (graphEdgeCell_incidence_iff v a right f).mp hq
    obtain ⟨i,j,hi,hj⟩ := both
    exact (graphEdgeCell_incidence_iff v a q.property.1 f).mpr ⟨i,j,hi.trans same,hj⟩
  · have right : (liftedGraph v a).Adj p.val.2 q.val.1 := same ▸ q.property.1.symm
    obtain ⟨f,_,_,hp,hq⟩ := common_face_of_cutEdges_at_vertex v a p.property.1.symm right other tri
    refine ⟨f,hp,?_⟩
    obtain ⟨i,j,hi,hj⟩ := (graphEdgeCell_incidence_iff v a right.symm f).mp hq
    exact (graphEdgeCell_incidence_iff v a q.property.1 f).mpr ⟨i,j,hi,hj.trans same⟩

private def otherFaceCut {f : CoverCell v a 3} (p : FaceCut v a S f) : FaceCut v a S f :=
  (existsUnique_otherFaceCut v a S p).exists.choose

private theorem otherFaceCut_ne {f : CoverCell v a 3} (p : FaceCut v a S f) :
    otherFaceCut v a S p ≠ p := (existsUnique_otherFaceCut v a S p).exists.choose_spec

private theorem otherFaceCut_other {f : CoverCell v a 3} (p : FaceCut v a S f) :
    otherFaceCut v a S (otherFaceCut v a S p) = p :=
  (existsUnique_otherFaceCut v a S (otherFaceCut v a S p)).unique
    (otherFaceCut_ne v a S _) (otherFaceCut_ne v a S p).symm

/-- The normal type of the half-level has a vertex for each cut midpoint,
and pairs the two crossed edges in each mixed lifted triangle. -/
def cutNormalType : NormalType (LiftIncidence v (Geometry.Schreier.Vertex a)) (CutEdge v a S) where
  edge := cutEdgeCell v a S
  other g :=
    let q := otherFaceCut v a S (f := g.face) ⟨g.vertex, g.property⟩
    ⟨(q.val,g.face), q.property⟩
  other_other g := by
    let p : FaceCut v a S g.face := ⟨g.vertex,g.property⟩
    exact Subtype.ext (Prod.ext (congrArg Subtype.val (otherFaceCut_other v a S p)) rfl)
  other_face _ := rfl
  other_edge g different := by
    let p : FaceCut v a S g.face := ⟨g.vertex,g.property⟩
    exact otherFaceCut_ne v a S p (faceCut_eq_of_base v a S (congrArg LiftedCell.base different))

/-- A finite cut supplies a normal type numbered by its actual number of
crossing edges, with the labels of the original cut midpoints. -/
theorem exists_numbered_cutNormalType (cut : FiniteCut (liftedGraph v a) S) :
    ∃ numbering : Fin (Nat.card (CutEdge v a S)) ≃ CutEdge v a S,
      ∃ s : NormalType (LiftIncidence v (Geometry.Schreier.Vertex a)) (Fin (Nat.card (CutEdge v a S))),
        ∀ i, s.edge i = cutEdgeCell v a S (numbering i) := by
  let _ := cut.finite_crossingEdges.fintype
  let e : CutEdge v a S ≃ Fin (Nat.card (CutEdge v a S)) :=
    Fintype.equivFinOfCardEq Nat.card_eq_fintype_card.symm
  exact ⟨e.symm, (cutNormalType v a S).reindex e.symm, fun _ => rfl⟩

def midpointPositions : CutEdge v a S → Ioo (0 : ℝ) 1 := fun _ => ⟨1/2, by norm_num, by norm_num⟩

variable [Fintype V]

/-- The geometric vertex of the cut type at parameter one half is the cut midpoint
already used to describe the half-level. -/
theorem cutNormalType_realizeVertex_half (p : CutEdge v a S) :
    (cutNormalType v a S).realizeVertex (midpointPositions v a S) p = cutMidpoint v a p := by
  let c := cutEdgeCell v a S p
  let h : unitInterval := ⟨1/2, by norm_num, by norm_num⟩
  let x := c.realization (by decide) (edgeParameter c.base h)
  change x = cutMidpoint v a p
  have xy : c.base.val = {p.val.1.1,p.val.2.1} := rfl
  have sameBase : x.1 = (cutMidpoint v a p).1 := by
    apply Subtype.ext
    funext i
    change (edgeParameter c.base h).val i =
      (faceMidpoint (K := K) (i := p.val.1.1) (j := p.val.2.1)
        (Finset.mem_insert_self _ _) (by simp)).val i
    rw [edgeParameter_half c.base xy (show (h : ℝ) = 1/2 from rfl), faceMidpoint_coord]
  have active := (cutMidpoint_active v a p).1
  have member : p.val.1.1 ∈ c.base.val := by rw [xy]; simp
  have sheet : v.sheetAt x p.val.1.1 = p.val.1.2 :=
    (c.sheetAt_realization (by decide) (edgeParameter c.base h) ⟨p.val.1.1,member⟩).trans
      (graphEdgeCell_left v a p.property.1 member)
  exact v.eq_of_base_and_sheet (sameBase.symm ▸ active.1) sameBase (sheet.trans active.2.symm)

/-- At the cut positions, every realized normal arc is contained in the half-level. -/
theorem cutNormalType_realizeArc_mem_halfLevel
    (g : Germ (LiftIncidence v (Geometry.Schreier.Vertex a)) (cutNormalType v a S).edge) (t : unitInterval) :
    (cutNormalType v a S).realizeArc (midpointPositions v a S) g t ∈ halfLevel v a S := by
  let normal := cutNormalType v a S
  let positions := midpointPositions v a S
  have first : height v a S (normal.realizeVertex positions g.vertex) = 1/2 := by
    rw [cutNormalType_realizeVertex_half v a S]
    exact cutMidpoint_half v a g.vertex
  have last : height v a S (normal.realizeVertex positions (normal.other g).vertex) = 1/2 := by
    rw [cutNormalType_realizeVertex_half v a S]
    exact cutMidpoint_half v a (normal.other g).vertex
  change height v a S (normal.realizeArc positions g t) = 1/2
  calc
    _ = (1-(t : ℝ)) * height v a S (normal.realizeVertex positions g.vertex) +
        (t : ℝ) * height v a S (normal.realizeVertex positions (normal.other g).vertex) :=
      normal.affineExtension_realizeArc positions (fun q => (cutValue S q : ℝ)) g t
    _ = _ := by rw [first,last]; ring

end

end WellNestedWordProblem.AnnulusSplitting.Tracks
