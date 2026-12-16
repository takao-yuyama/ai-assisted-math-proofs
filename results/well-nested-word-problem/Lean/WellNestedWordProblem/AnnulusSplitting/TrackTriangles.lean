import WellNestedWordProblem.AnnulusSplitting.TrackSegments

/-! Local equations for intersections with lifted triangles and edges. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set SimpleGraph WellNestedWordProblem.GraphEnds WNExternal.OpenAI.Polyhedron
open scoped Topology BigOperators

noncomputable section

variable {V G : Type} [Fintype V] [DecidableEq V] [Group G]
variable {K : AbstractSimplicialComplex V} (v : Voltage K G) (a : G)

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusTrackTriangles : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {S : Set (V × Geometry.Schreier.Vertex a)}

omit [DecidableEq V] in
private theorem sum_simplex_coords {cell : Finset V} (x : simplex cell) :
    ∑ i ∈ cell, x.val i = 1 := by
  calc
    _ = ∑ i : V, x.val i :=
      Finset.sum_subset (Finset.subset_univ cell) (fun i _ hi => x.property.2.2 i hi)
    _ = _ := x.property.2.1

/-- The height on a monochromatic lifted face is constant. -/
theorem height_liftFace_constant {cell : Finset V} (face : cell ∈ K.faces) {root : V}
    (hr : root ∈ cell) (s : Geometry.Schreier.Vertex a) (x : simplex cell) (c : ℤ)
    (constant : ∀ j ∈ cell, cutValue S (j, Geometry.Schreier.rightTranslate a (v.value root j) s) = c) :
    height v a S (v.liftFace face hr s x) = c := by
  unfold height
  rw [v.affineExtension_liftFace face hr s]
  calc
    _ = ∑ j ∈ cell, x.val j * (c : ℝ) := by
      apply Finset.sum_congr rfl
      intro j hj
      change x.val j * (cutValue S (j, Geometry.Schreier.rightTranslate a (v.value root j) s) : ℝ) = _
      rw [constant j hj]
    _ = _ := by rw [← Finset.sum_mul, sum_simplex_coords, one_mul]

omit [DecidableEq V] in
private theorem path_coord {cell : Finset V} (x y : simplex cell) (t : unitInterval) (i : V) :
    (simplexPath x y t).val i = (1 - (t : ℝ)) * x.val i + (t : ℝ) * y.val i := by
  rw [simplexPath_val, AffineMap.lineMap_apply_module]
  rfl

omit [DecidableEq V] in
private theorem coord_vertex_zero {i j : V} (ne : i ≠ j) : (vertex K i).val j = 0 := by
  classical
  simp [vertex, ne.symm]

/-- In a mixed triangle, the height-one-half set is exactly the straight
segment joining the two crossed midpoints. The first vertex is alone on its side. -/
theorem halfLevel_lifted_triangle_iff {i j k root : V} (face : ({i,j,k} : Finset V) ∈ K.faces)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (hr : root ∈ ({i,j,k} : Finset V)) (s : Geometry.Schreier.Vertex a) (x : simplex {i,j,k})
    (opposite : ¬ ((i,Geometry.Schreier.rightTranslate a (v.value root i) s) ∈ S ↔
      (j,Geometry.Schreier.rightTranslate a (v.value root j) s) ∈ S))
    (same : (j,Geometry.Schreier.rightTranslate a (v.value root j) s) ∈ S ↔
      (k,Geometry.Schreier.rightTranslate a (v.value root k) s) ∈ S) :
    v.liftFace face hr s x ∈ halfLevel v a S ↔
      ∃ t : unitInterval, x = simplexPath
        (faceMidpoint (K := K) (i := i) (j := k) (by simp) (by simp))
        (faceMidpoint (K := K) (i := i) (j := j) (by simp) (by simp)) t := by
  let u := (i,Geometry.Schreier.rightTranslate a (v.value root i) s)
  let w := (j,Geometry.Schreier.rightTranslate a (v.value root j) s)
  let z := (k,Geometry.Schreier.rightTranslate a (v.value root k) s)
  let first := faceMidpoint (K := K) (cell := {i,j,k}) (i := i) (j := k) (by simp) (by simp)
  let last := faceMidpoint (K := K) (cell := {i,j,k}) (i := i) (j := j) (by simp) (by simp)
  change (height v a S (v.liftFace face hr s x) = 1/2) ↔
    ∃ t : unitInterval, x = simplexPath first last t
  have eval : height v a S (v.liftFace face hr s x) =
      triangleValue S u w z (x.val i) (x.val j) (x.val k) := by
    unfold height
    rw [v.affineExtension_liftFace face hr s]
    have ha : i ∉ ({j,k} : Finset V) := by simp [ij,ik]
    have hb : j ∉ ({k} : Finset V) := by simp [jk]
    rw [Finset.sum_insert ha, Finset.sum_insert hb, Finset.sum_singleton]
    change x.val i * (cutValue S u : ℝ) +
      (x.val j * (cutValue S w : ℝ) + x.val k * (cutValue S z : ℝ)) = _
    simp only [triangleValue, add_assoc]
  have total : x.val i + x.val j + x.val k = 1 := by
    have ha : i ∉ ({j,k} : Finset V) := by simp [ij,ik]
    have hb : j ∉ ({k} : Finset V) := by simp [jk]
    simpa only [Finset.sum_insert ha, Finset.sum_insert hb, Finset.sum_singleton, add_assoc]
      using sum_simplex_coords x
  have coords (t : unitInterval) :
      (simplexPath first last t).val i = 1/2 ∧
      (simplexPath first last t).val j = (t : ℝ)/2 ∧
      (simplexPath first last t).val k = (1-(t : ℝ))/2 := by
    simp only [path_coord, first,last,faceMidpoint_coord,vertex_coordinate_self,
      coord_vertex_zero ij,coord_vertex_zero ik,coord_vertex_zero jk,
      coord_vertex_zero ij.symm,coord_vertex_zero ik.symm,coord_vertex_zero jk.symm]
    exact ⟨by ring, by ring, by ring⟩
  rw [eval, triangle_half_iff_segment S u w z _ _ _ (x.property.1 _) (x.property.1 _) total opposite same]
  constructor
  · rintro ⟨t,ht,ci,cj,ck⟩
    let r : unitInterval := ⟨t,ht⟩
    obtain ⟨pi,pj,pk⟩ := coords r
    refine ⟨r, Subtype.ext (funext fun b => ?_)⟩
    by_cases bi : b = i
    · simpa only [bi] using ci.trans pi.symm
    by_cases bj : b = j
    · simpa only [bj] using cj.trans pj.symm
    by_cases bk : b = k
    · simpa only [bk] using ck.trans pk.symm
    have outside : b ∉ ({i,j,k} : Finset V) := by simp [bi,bj,bk]
    exact (x.property.2.2 b outside).trans ((simplexPath first last r).property.2.2 b outside).symm
  · rintro ⟨t,rfl⟩
    exact ⟨t,t.property,coords t⟩

/-- Traverse a lifted edge using its affine parameter from zero to one. -/
def liftedEdgePoint {x y : V × Geometry.Schreier.Vertex a} (edge : (liftedGraph v a).Adj x y)
    (t : unitInterval) : CosetCover v a :=
  v.liftFace edge.1.2 (Finset.mem_insert_self x.1 _) x.2
    (simplexPath (faceVertex (K := K) (a := x.1) (by simp))
      (faceVertex (K := K) (a := y.1) (by simp)) t)

theorem height_liftedEdgePoint {x y : V × Geometry.Schreier.Vertex a} (edge : (liftedGraph v a).Adj x y)
    (t : unitInterval) : height v a S (liftedEdgePoint v a edge t) = edgeValue S x y t := by
  have hx : x.1 ∈ ({x.1,y.1} : Finset V) := by simp
  have hy : y.1 ∈ ({x.1,y.1} : Finset V) := by simp
  have eval := v.affineExtension_liftFace_path edge.1.2 hx x.2 (fun p => (cutValue S p : ℝ))
    (faceVertex (K := K) hx) (faceVertex (K := K) hy) t
  rw [v.liftFace_vertex edge.1.2 hx hx,v.liftFace_vertex edge.1.2 hx hy,v.self,Voltage.rightAct_one,
    v.affineExtension_vertex, v.affineExtension_vertex] at eval
  have arrives : Voltage.rightAct (A := Geometry.Schreier.Vertex a) (v.value x.1 y.1) x.2 = y.2 := edge.2
  rw [arrives] at eval
  exact eval

theorem liftedEdgePoint_half_iff {x y : V × Geometry.Schreier.Vertex a} (edge : (liftedGraph v a).Adj x y)
    (t : unitInterval) : liftedEdgePoint v a edge t ∈ halfLevel v a S ↔
      ¬ (x ∈ S ↔ y ∈ S) ∧ (t : ℝ) = 1/2 := by
  change height v a S (liftedEdgePoint v a edge t) = 1/2 ↔ _
  rw [height_liftedEdgePoint, edge_half_iff]

end

end WellNestedWordProblem.AnnulusSplitting.Tracks
