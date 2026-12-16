import WellNestedWordProblem.AnnulusSplitting.CutEdgeSide
import WellNestedWordProblem.AnnulusSplitting.GeodesicClosed

/-! Closed simplex charts of the covered two-complex carry continuous
levels whose signs are intrinsic to the represented point. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron
open scoped BigOperators

noncomputable section

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusSideCharts {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G : Type} [Fintype V] [DecidableEq V] [Group G] {K : AbstractSimplicialComplex V}
variable (v : Voltage K G) (a : G)

/-- Closed charts for a lifted vertex, an oriented lifted edge, or a
lifted triangle. Vertices and edges need not belong to a triangle. -/
inductive CutChart where
  | vertex (x : V × Geometry.Schreier.Vertex a)
  | edge {x y : V × Geometry.Schreier.Vertex a} (adj : (liftedGraph v a).Adj x y)
  | face (f : CoverCell v a 3)

namespace CutChart

variable {v a}

def Param : CutChart v a → Type
  | .vertex _ => Unit
  | .edge _ => unitInterval
  | .face f => simplex f.base.val

instance instTopologicalSpaceParam (c : CutChart v a) : TopologicalSpace c.Param :=
  match c with
  | .vertex _ => inferInstanceAs (TopologicalSpace Unit)
  | .edge _ => inferInstanceAs (TopologicalSpace unitInterval)
  | .face f => inferInstanceAs (TopologicalSpace (simplex f.base.val))

instance instCompactSpaceParam (c : CutChart v a) : CompactSpace c.Param :=
  match c with
  | .vertex _ => inferInstanceAs (CompactSpace Unit)
  | .edge _ => inferInstanceAs (CompactSpace unitInterval)
  | .face f => isCompact_iff_compactSpace.mp (simplex_compact f.base.val)

def realize : (c : CutChart v a) → C(c.Param, CosetCover v a)
  | .vertex x => ⟨fun _ => (fiberAtVertex v a x.1 x.2).val,continuous_const⟩
  | .edge adj => ⟨liftedGraphEdgePath v a adj,(liftedGraphEdgePath v a adj).continuous⟩
  | .face f => f.realization (by decide)

def HasVertex : CutChart v a → (V × Geometry.Schreier.Vertex a) → Prop
  | .vertex x, z => z = x
  | .edge (x := x) (y := y) _, z => z = x ∨ z = y
  | .face f, z => f.HasVertex z

theorem hasVertex_of_active {c : CutChart v a} {t : c.Param} {z : V × Geometry.Schreier.Vertex a}
    (h : activeVertex v a (c.realize t) z) : c.HasVertex z := by
  cases c with
  | vertex x => exact activeVertex_at_liftedVertex v a h
  | edge adj =>
    change unitInterval at t
    change activeVertex v a (liftedEdgePoint v a adj t) z at h
    rw [← liftedEdgePoint_eq_realization] at h
    obtain ⟨first,last⟩ := liftedGraphEdgeCell_ends v a adj
    exact LiftedCell.eq_end_of_hasVertex first last (hasVertex_of_active_in_chart v a (by decide) h) adj.1.1
  | face f => exact hasVertex_of_active_in_chart v a (by decide) h

variable {S : Set (V × Geometry.Schreier.Vertex a)}

open Classical in
def level (p : CutEdge v a S → EdgePosition) : (c : CutChart v a) → c.Param → ℝ
  | .vertex x, _ => if x ∈ S then 1 else -1
  | .edge adj, t => cutGraphEdgeLevel v a p adj t
  | .face f, q => cutFaceLevel v a p f q

theorem continuous_level (p : CutEdge v a S → EdgePosition) (c : CutChart v a) : Continuous (c.level p) := by
  cases c with
  | vertex _ => exact continuous_const
  | edge adj => exact continuous_cutGraphEdgeLevel v a p adj
  | face f => exact continuous_cutFaceLevel v a p f

theorem level_eq_zero_iff (p : CutEdge v a S → EdgePosition) (c : CutChart v a) (q : c.Param) :
    c.level p q = 0 ↔ c.realize q ∈ cutGeodesicTrace v a p := by
  classical
  cases c with
  | vertex x =>
    rw [cutGeodesicTrace_eq_projective_trace]
    have off := (cutNormalType v a S).vertexFiber_not_mem_trace
      (projectivePositions (fun e => cutCoordinate v a e (p e))) x.1 x.2
    refine iff_of_false ?_ off
    simp only [level]
    split_ifs <;> norm_num
  | edge adj => exact cutGraphEdgeLevel_eq_zero_iff v a p adj q
  | face f => exact cutFaceLevel_eq_zero_iff v a p f q

end CutChart

private def liftedSupportCell (z : CosetCover v a) {k : ℕ} (size : (positiveSupport v a z).card = k) :
    CoverCell v a k where
  base := ⟨positiveSupport v a z, positiveSupport_face v a z,size⟩
  sheet i := v.sheetAt z i.val
  coherent i j := v.sheetAt_chart ((mem_positiveSupport v a).mp i.property) ((mem_positiveSupport v a).mp j.property)

theorem vertexPoint_of_support_singleton {z : CosetCover v a} {i : V}
    (single : positiveSupport v a z = {i}) : z = (fiberAtVertex v a i (v.sheetAt z i)).val := by
  let q : simplex (positiveSupport v a z) := ⟨z.1.val,point_mem_supportSimplex v a z⟩
  have hi : i ∈ positiveSupport v a z := by simp [single]
  have eq : q = faceVertex (K := K) hi := simplex_eq_vertex_of_supported q hi
    (fun j h => q.property.2.2 j (by simpa [single] using h))
  let cell := liftedSupportCell v a z (Finset.card_eq_one.mpr ⟨i,single⟩)
  have whole : cell.realization (by decide) q = z := by
    have active := (mem_positiveSupport v a).mp hi
    refine v.eq_of_base_and_sheet (p := cell.realization (by decide) q) (q := z) (i := i) active rfl ?_
    exact cell.sheetAt_realization (by decide) q ⟨i,hi⟩
  calc
    z = cell.realization (by decide) q := whole.symm
    _ = (fiberAtVertex v a i (v.sheetAt z i)).val := by
      rw [eq]
      exact cell.realization_vertexFiber (by decide) ⟨i,hi⟩

/-- A point with two positive coordinates is in the open edge between
the corresponding lifted vertices, in the stated coordinate. -/
theorem edgePoint_of_support_pair {z : CosetCover v a} {i j : V} (different : i ≠ j)
    (pair : positiveSupport v a z = {i,j}) :
    ∃ (adj : (liftedGraph v a).Adj (vertexAt v a z i) (vertexAt v a z j)) (t : unitInterval),
      (t : ℝ) = z.1.val j ∧ liftedEdgePoint v a adj t = z := by
  have hi : 0 < z.1.val i := (mem_positiveSupport v a).mp (by simp [pair])
  have hj : 0 < z.1.val j := (mem_positiveSupport v a).mp (by simp [pair])
  let u := vertexAt v a z i
  let w := vertexAt v a z j
  let adj : (liftedGraph v a).Adj u w := activeVertex_adj v a (activeVertex_at v a hi) (activeVertex_at v a hj) different
  let e := liftedGraphEdgeCell v a adj
  have cover : z.1.val ∈ simplex e.base.val := by
    change z.1.val ∈ simplex ({i,j} : Finset V)
    rw [← pair]
    exact point_mem_supportSimplex v a z
  let q : simplex e.base.val := ⟨z.1.val,cover⟩
  have total := q.property.2.1
  rw [← Finset.sum_subset (Finset.subset_univ e.base.val) (fun k _ h => q.property.2.2 k h)] at total
  change (∑ k ∈ ({i,j} : Finset V), z.1.val k) = 1 at total
  rw [Finset.sum_pair different] at total
  let t : unitInterval := ⟨z.1.val j,hj.le,by linarith only [total,hi]⟩
  have first := (liftedGraphEdgeCell_ends v a adj).1
  have last := (liftedGraphEdgeCell_ends v a adj).2
  have parameter : q = graphEdgeParameter v a adj t :=
    simplex_eq_path_of_supported q first.member last.member different (fun _ h => q.property.2.2 _ h) t rfl
  refine ⟨adj,t,rfl,?_⟩
  rw [← liftedEdgePoint_eq_realization,← parameter]
  exact v.eq_of_base_and_sheet hi rfl ((e.sheetAt_realization (by decide) q ⟨i,first.member⟩).trans first.sheet)

/-- The closed vertex, edge and triangle charts cover every point of a
two-dimensional simplicial cover. -/
theorem exists_cutChart_realization (dim : ∀ F ∈ K.faces, F.card ≤ 3) (z : CosetCover v a) :
    ∃ (c : CutChart v a) (t : c.Param), c.realize t = z := by
  obtain ⟨i,hi⟩ := exists_positive K z.1
  have positive : 0 < (positiveSupport v a z).card := Finset.card_pos.mpr ⟨i,(mem_positiveSupport v a).mpr hi⟩
  have bound := dim _ (positiveSupport_face v a z)
  have sizes : (positiveSupport v a z).card = 1 ∨ (positiveSupport v a z).card = 2 ∨
      (positiveSupport v a z).card = 3 := by omega
  rcases sizes with one | two | three
  · obtain ⟨j,hs⟩ := Finset.card_eq_one.mp one
    exact ⟨.vertex (vertexAt v a z j),(),(vertexPoint_of_support_singleton v a hs).symm⟩
  · obtain ⟨j,k,ne,hs⟩ := Finset.card_eq_two.mp two
    obtain ⟨adj,t,_,hit⟩ := edgePoint_of_support_pair v a ne hs
    exact ⟨.edge adj,t,hit⟩
  · let f := liftedSupportCell v a z three
    let q : simplex f.base.val := ⟨z.1.val,point_mem_supportSimplex v a z⟩
    exact ⟨.face f,q,v.eq_of_base_and_sheet hi rfl
      (f.sheetAt_realization (by decide) q ⟨i,(mem_positiveSupport v a).mpr hi⟩)⟩

private theorem edgePoint_endCoordinates {x y : V × Geometry.Schreier.Vertex a} (e : (liftedGraph v a).Adj x y)
    (r : unitInterval) : (liftedEdgePoint v a e r).1.val x.1 = 1 - (r : ℝ) ∧
      (liftedEdgePoint v a e r).1.val y.1 = (r : ℝ) := by
  have ne : x.1 ≠ y.1 := e.1.1
  constructor
  · simp [liftedEdgePoint_coord,vertex_coordinate_self,show (vertex K y.1).val x.1 = 0 by simp [vertex,ne]]
  · simp [liftedEdgePoint_coord,vertex_coordinate_self,show (vertex K x.1).val y.1 = 0 by simp [vertex,ne.symm]]

omit [Fintype V] in
private theorem edgeLevel_congr {S : Set (V × Geometry.Schreier.Vertex a)} (p : CutEdge v a S → EdgePosition)
    {x y u w : V × Geometry.Schreier.Vertex a} (e : (liftedGraph v a).Adj x y) (adj : (liftedGraph v a).Adj u w)
    (hx : x = u) (hy : y = w) {r t : unitInterval} (hr : r = t) :
    cutGraphEdgeLevel v a p e r = cutGraphEdgeLevel v a p adj t := by
  subst u w t
  rfl

namespace CutChart

variable {v a} {S : Set (V × Geometry.Schreier.Vertex a)} (p : CutEdge v a S → EdgePosition)

private theorem level_sign_of_support_singleton {c : CutChart v a} {q : c.Param} {i : V}
    (single : positiveSupport v a (c.realize q) = {i}) :
    (0 < c.level p q ↔ vertexAt v a (c.realize q) i ∈ S) ∧
      (c.level p q < 0 ↔ vertexAt v a (c.realize q) i ∉ S) := by
  classical
  let z := c.realize q
  let u := vertexAt v a z i
  change positiveSupport v a z = {i} at single
  have hi : i ∈ positiveSupport v a z := by rw [single]; exact Finset.mem_singleton_self _
  have positive : activeVertex v a z u := activeVertex_at v a ((mem_positiveSupport v a).mp hi)
  have there := CutChart.hasVertex_of_active positive
  have off (k : V) (hk : k ≠ i) : z.1.val k = 0 :=
    (point_mem_supportSimplex v a z).2.2 k (show k ∉ positiveSupport v a z from by
      rwa [single,Finset.mem_singleton])
  change (0 < c.level p q ↔ u ∈ S) ∧ (c.level p q < 0 ↔ u ∉ S)
  cases c with
  | vertex x =>
    have eq : u = x := there
    by_cases hx : x ∈ S <;> simp [level,eq,hx,show ¬ (1 : ℝ) < 0 by norm_num]
  | @edge x y adj =>
    change unitInterval at q
    have whereU : u = x ∨ u = y := there
    have value := edgePoint_endCoordinates v a adj q
    change (0 < cutGraphEdgeLevel v a p adj q ↔ u ∈ S) ∧ (cutGraphEdgeLevel v a p adj q < 0 ↔ u ∉ S)
    rcases whereU with first | last
    · have base : i = x.1 := congrArg Prod.fst first
      have zero : (q : ℝ) = 0 := value.2.symm.trans (off y.1 (base.symm ▸ (Ne.symm adj.1.1)))
      rw [show q = 0 from Subtype.ext zero,first]
      exact cutGraphEdgeLevel_start v a p adj
    · have base : i = y.1 := congrArg Prod.fst last
      have zero : 1 - (q : ℝ) = 0 := value.1.symm.trans (off x.1 (base.symm ▸ adj.1.1))
      have one : (q : ℝ) = 1 := by linarith only [zero]
      rw [show q = 1 from Subtype.ext one,last]
      exact cutGraphEdgeLevel_finish v a p adj
  | face f =>
    have atFace : f.HasVertex u := there
    let j : f.base.val := ⟨i,atFace.member⟩
    have parameter : q = faceVertex (K := K) j.property := simplex_eq_vertex_of_supported q j.property off
    have lifted : liftedCellVertex v a f j = u := Prod.ext rfl atFace.sheet
    change (0 < cutFaceLevel v a p f q ↔ u ∈ S) ∧ (cutFaceLevel v a p f q < 0 ↔ u ∉ S)
    rw [parameter,← lifted]
    exact cutFaceLevel_vertex v a p f j

private theorem level_sign_of_support_pair {c : CutChart v a} {q : c.Param} {z : CosetCover v a} {i j : V}
    (hit : c.realize q = z) (ne : i ≠ j) (pair : positiveSupport v a z = {i,j})
    (adj : (liftedGraph v a).Adj (vertexAt v a z i) (vertexAt v a z j))
    (r : unitInterval) (parameter : (r : ℝ) = z.1.val j) :
    (0 < c.level p q ↔ 0 < cutGraphEdgeLevel v a p adj r) ∧
      (c.level p q < 0 ↔ cutGraphEdgeLevel v a p adj r < 0) := by
  let u := vertexAt v a z i
  let w := vertexAt v a z j
  have activeI := activeVertex_at v a ((mem_positiveSupport v a (p := z) (i := i)).mp (by simp [pair]))
  have activeJ := activeVertex_at v a ((mem_positiveSupport v a (p := z) (i := j)).mp (by simp [pair]))
  have atI : c.HasVertex u := CutChart.hasVertex_of_active (t := q) (by rw [hit]; exact activeI)
  have atJ : c.HasVertex w := CutChart.hasVertex_of_active (t := q) (by rw [hit]; exact activeJ)
  have off (k : V) (hk : k ∉ ({i,j} : Finset V)) : z.1.val k = 0 :=
    (point_mem_supportSimplex v a z).2.2 k (show k ∉ positiveSupport v a z from pair.symm ▸ hk)
  change (0 < c.level p q ↔ 0 < cutGraphEdgeLevel v a p adj r) ∧
    (c.level p q < 0 ↔ cutGraphEdgeLevel v a p adj r < 0)
  cases c with
  | vertex _ => exact (ne (congrArg Prod.fst ((show u = _ from atI).trans (show w = _ from atJ).symm))).elim
  | @edge x y e =>
    change unitInterval at q
    change u = x ∨ u = y at atI
    change w = x ∨ w = y at atJ
    change (0 < cutGraphEdgeLevel v a p e q ↔ 0 < cutGraphEdgeLevel v a p adj r) ∧
      (cutGraphEdgeLevel v a p e q < 0 ↔ cutGraphEdgeLevel v a p adj r < 0)
    have coords := edgePoint_endCoordinates v a e q
    have pointCoord (k : V) : (liftedEdgePoint v a e q).1.val k = z.1.val k :=
      congrArg (fun q : CosetCover v a => q.1.val k) hit
    have distinct : u ≠ w := fun eq => ne (congrArg Prod.fst eq)
    have value : cutGraphEdgeLevel v a p e q = cutGraphEdgeLevel v a p adj r := by
      rcases atI with hx | hy
      · have last := atJ.resolve_left (fun same => distinct (hx.trans same.symm))
        have j_y : j = y.1 := congrArg Prod.fst last
        have q_r : q = r := Subtype.ext (coords.2.symm.trans ((pointCoord _).trans (j_y ▸ parameter.symm)))
        exact edgeLevel_congr v a p e adj hx.symm last.symm q_r
      · have first := atJ.resolve_right (fun same => distinct (hy.trans same.symm))
        have j_x : j = x.1 := congrArg Prod.fst first
        have q_r : reversedParameter q = r := Subtype.ext
          (coords.1.symm.trans ((pointCoord _).trans (j_x ▸ parameter.symm)))
        rw [← cutGraphEdgeLevel_reverse v a p e q]
        exact edgeLevel_congr v a p e.symm adj hy.symm first.symm q_r
    rw [value]
    exact ⟨Iff.rfl,Iff.rfl⟩
  | face f =>
    have first : f.HasVertex u := atI
    have last : f.HasVertex w := atJ
    let x : f.base.val := ⟨i,first.member⟩
    let y : f.base.val := ⟨j,last.member⟩
    have hx : liftedCellVertex v a f x = u := Prod.ext rfl first.sheet
    have hy : liftedCellVertex v a f y = w := Prod.ext rfl last.sheet
    have coordinate (k : V) : q.val k = z.1.val k := congrArg (fun w : CosetCover v a => w.1.val k) hit
    have onPath : q = simplexPath (faceVertex (K := K) x.property) (faceVertex (K := K) y.property) r :=
      simplex_eq_path_of_supported q x.property y.property ne (fun k hk => (coordinate k).trans (off k hk))
        r (parameter.trans (coordinate j).symm)
    have edge : (liftedGraph v a).Adj (liftedCellVertex v a f x) (liftedCellVertex v a f y) := by rw [hx,hy]; exact adj
    have value : cutGraphEdgeLevel v a p edge r = cutGraphEdgeLevel v a p adj r :=
      edgeLevel_congr v a p edge adj hx hy rfl
    change (0 < cutFaceLevel v a p f q ↔ _) ∧ (cutFaceLevel v a p f q < 0 ↔ _)
    rw [onPath,← value]
    exact cutFaceLevel_sign_eq_cutGraphEdgeLevel v a p edge r

private theorem isFace_of_support_card_gt_two {c : CutChart v a} {q : c.Param}
    (large : 2 < (positiveSupport v a (c.realize q)).card) : ∃ f, c = .face f := by
  have bound (E : Finset V) (small : E.card ≤ 2)
      (covers : ∀ z, c.HasVertex z → z.1 ∈ E) : False := by
    have sub : positiveSupport v a (c.realize q) ⊆ E := by
      intro i hi
      exact covers (vertexAt v a (c.realize q) i)
        (CutChart.hasVertex_of_active (activeVertex_at v a ((mem_positiveSupport v a).mp hi)))
    have le := (Finset.card_le_card sub).trans small
    omega
  cases c with
  | vertex u =>
    exact (bound {u.1} (by simp) (fun _ hz => by rw [show _ = u from hz]; simp)).elim
  | @edge u w adj =>
    exact (bound {u.1,w.1} (by rw [Finset.card_pair adj.1.1]) (fun z hz => by
      rcases (show z = u ∨ z = w from hz) with rfl | rfl <;> simp)).elim
  | face f => exact ⟨f,rfl⟩

/-- The signs recorded in any two closed simplex charts agree at a
common point, including along edges in no triangle. -/
theorem level_sign_eq_of_realize_eq {c d : CutChart v a} {q : c.Param} {r : d.Param}
    (same : c.realize q = d.realize r) :
    (0 < c.level p q ↔ 0 < d.level p r) ∧ (c.level p q < 0 ↔ d.level p r < 0) := by
  let z := c.realize q
  obtain ⟨i,hi⟩ := exists_positive K z.1
  have positive : 0 < (positiveSupport v a z).card := Finset.card_pos.mpr ⟨i,(mem_positiveSupport v a).mpr hi⟩
  by_cases small : (positiveSupport v a z).card ≤ 2
  · have sizes : (positiveSupport v a z).card = 1 ∨ (positiveSupport v a z).card = 2 := by omega
    rcases sizes with one | two
    · obtain ⟨j,hs⟩ := Finset.card_eq_one.mp one
      have left := level_sign_of_support_singleton p hs
      have right := level_sign_of_support_singleton p (show positiveSupport v a (d.realize r) = {j} from same ▸ hs)
      rw [← same] at right
      exact ⟨left.1.trans right.1.symm,left.2.trans right.2.symm⟩
    · obtain ⟨j,k,ne,hs⟩ := Finset.card_eq_two.mp two
      obtain ⟨adj,t,parameter,_⟩ := edgePoint_of_support_pair v a ne hs
      have left := level_sign_of_support_pair p (q := q) rfl ne hs adj t parameter
      have right := level_sign_of_support_pair p (q := r) same.symm ne hs adj t parameter
      exact ⟨left.1.trans right.1.symm,left.2.trans right.2.symm⟩
  · obtain ⟨f,rfl⟩ := isFace_of_support_card_gt_two (c := c) (q := q) (lt_of_not_ge small)
    obtain ⟨g,rfl⟩ := isFace_of_support_card_gt_two (c := d) (q := r) (same ▸ lt_of_not_ge small)
    exact cutFaceLevel_sign_eq_of_realization_eq v a p same

end CutChart

end

end WellNestedWordProblem.AnnulusSplitting.Tracks

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.CutChart.level_sign_eq_of_realize_eq
