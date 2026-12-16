import WellNestedWordProblem.AnnulusSplitting.ContactComponents

/-! Compare the two signed levels near a shared positioned edge using
their values at the three vertices of the lifted triangle. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry.NormalPattern WNExternal.OpenAI.Polyhedron
open WellNestedWordProblem.Geometry.NormalPattern.NormalType
open WellNestedWordProblem.Geometry.NormalPattern.IdealTriangle
open WellNestedWordProblem.Geometry.NormalPattern.IdealTriangle.Projective
open scoped BigOperators

noncomputable section

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusContactOrder {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G : Type} [Fintype V] [DecidableEq V] [Group G] {K : AbstractSimplicialComplex V}
variable (v : Voltage K G) (a : G)

private theorem sum_face_barycentric {f : CoverCell v a 3} (x : simplex f.base.val) :
    ∑ i : f.base.val, x.val i.val = 1 := by
  rw [Finset.sum_coe_sort f.base.val]
  calc
    _ = ∑ i : V, x.val i :=
      Finset.sum_subset (Finset.subset_univ f.base.val) (fun i _ hi => x.property.2.2 i hi)
    _ = 1 := x.property.2.1

private theorem sum_faceVertex_coordinate {f : CoverCell v a 3} (x : simplex f.base.val) (j : f.base.val) :
    ∑ i : f.base.val, x.val i.val * (faceVertex (K := K) i.property).val j.val = x.val j.val := by
  classical
  rw [Finset.sum_eq_single j (fun i _ hij => ?_) (by simp)]
  · simp [faceVertex,vertex]
  · have ne : j.val ≠ i.val := fun eq => hij (Subtype.ext eq.symm)
    simp [faceVertex,vertex,ne]

variable {S : Set (V × Geometry.Schreier.Vertex a)} (p : CutEdge v a S → EdgePosition)

/-- The affine cut level on a triangle is the barycentric average of its
three vertex values. -/
theorem cutFaceLevel_eq_sum_faceVertex (f : CoverCell v a 3) (x : simplex f.base.val) :
    cutFaceLevel v a p f x =
      ∑ i : f.base.val, x.val i.val * cutFaceLevel v a p f (faceVertex (K := K) i.property) := by
  classical
  by_cases present : Nonempty ((cutNormalType v a S).faceGerms f)
  · obtain ⟨⟨g,hg⟩⟩ := present
    subst f
    let c := arcCorners g
    let P := projectivePositions (fun e => cutCoordinate v a e (p e))
    let d := (cutEndpointSign v a S g.vertex c.corner : ℝ)
    let b := ((cutNormalType v a S).realizeVertex P g.vertex).1.val c.first
    let e := ((cutNormalType v a S).realizeVertex P ((cutNormalType v a S).other g).vertex).1.val c.last
    have eq (q : simplex g.face.base.val) :
        cutFaceLevel v a p g.face q = d * (q.val c.first / b + q.val c.last / e - 1) :=
      cutFaceLevel_of_germ v a p q ⟨g,rfl⟩
    let j : g.face.base.val := ⟨c.first,by rw [c.faceBase]; simp⟩
    let k : g.face.base.val := ⟨c.last,by rw [c.faceBase]; simp⟩
    have one := sum_face_barycentric v a x
    have first := sum_faceVertex_coordinate v a x j
    have last := sum_faceVertex_coordinate v a x k
    change ∑ i : g.face.base.val, x.val i.val * (faceVertex (K := K) i.property).val c.first = x.val c.first at first
    change ∑ i : g.face.base.val, x.val i.val * (faceVertex (K := K) i.property).val c.last = x.val c.last at last
    simp only [eq]
    symm
    calc
      _ = d * ∑ i : g.face.base.val, x.val i.val *
          ((faceVertex (K := K) i.property).val c.first / b +
           (faceVertex (K := K) i.property).val c.last / e - 1) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun _ _ => mul_left_comm ..)
      _ = _ := by
        simp only [div_eq_mul_inv,mul_sub,mul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib,
          ←mul_assoc,←Finset.sum_mul,mul_one,one,first,last]
  · have eq (q : simplex f.base.val) : cutFaceLevel v a p f q =
        if ∀ i : f.base.val, liftedCellVertex v a f i ∈ S then 1 else -1 := by
      simp only [cutFaceLevel,dite_eq_right present]
    simp only [eq,←Finset.sum_mul,sum_face_barycentric v a x,one_mul]

private def edgeParam (r : EdgePosition) : unitInterval :=
  ⟨sideParameter r.val,(sideParameter_mem r.property).1.le,(sideParameter_mem r.property).2.le⟩

private theorem cutFaceLevel_zero_at_face_edge_position {f : CoverCell v a 3} {i j : f.base.val}
    (hi : liftedCellVertex v a f i ∈ S) (hj : liftedCellVertex v a f j ∉ S) :
    let e := faceCrossingEdge v a S hi hj
    cutFaceLevel v a p f (simplexPath (faceVertex (K := K) i.property) (faceVertex (K := K) j.property)
      (edgeParam (p e))) = 0 := by
  dsimp only
  let e := faceCrossingEdge v a S hi hj
  let t := edgeParam (p e)
  have hit := (liftedEdgePoint_mem_cutGeodesicTrace_iff v a p e t).mpr rfl
  rw [liftedEdgePoint_eq_face_path v a e.property.1 (faceCrossingEdge_incident v a S hi hj)
    (i := i) (j := j) rfl rfl] at hit
  exact (cutFaceLevel_eq_zero_iff v a p f _).mpr hit

private theorem position_lt_of_cutFaceLevel_pos {f : CoverCell v a 3} {i j : f.base.val}
    (hi : liftedCellVertex v a f i ∈ S) (hj : liftedCellVertex v a f j ∉ S) {r : EdgePosition}
    (pos : 0 < cutFaceLevel v a p f
      (simplexPath (faceVertex (K := K) i.property) (faceVertex (K := K) j.property) (edgeParam r))) :
    r < p (faceCrossingEdge v a S hi hj) := by
  let vi := faceVertex (K := K) i.property
  let vj := faceVertex (K := K) j.property
  let F := cutFaceLevel v a p f
  let s := edgeParam (p (faceCrossingEdge v a S hi hj))
  have zero : F (simplexPath vi vj s) = 0 := cutFaceLevel_zero_at_face_edge_position v a p hi hj
  have step : 0 < F vi - F vj := sub_pos.mpr
    (((cutFaceLevel_vertex v a p f j).2.mpr hj).trans ((cutFaceLevel_vertex v a p f i).1.mpr hi))
  have positive : 0 < ((s : ℝ)-(edgeParam r : ℝ)) * (F vi-F vj) := by
    calc
      0 < F (simplexPath vi vj (edgeParam r)) - F (simplexPath vi vj s) := by
        rw [zero,sub_zero]
        exact pos
      _ = _ := by
        dsimp only [F]
        rw [cutFaceLevel_simplexPath,cutFaceLevel_simplexPath]
        ring
  apply lt_of_not_ge
  intro reversed
  have cmp := sideParameter_strictMonoOn.monotoneOn (p (faceCrossingEdge v a S hi hj)).property r.property reversed
  exact (not_lt_of_ge cmp) (sub_pos.mp ((mul_pos_iff_of_pos_right step).mp positive))

variable {A B : Set (V × Geometry.Schreier.Vertex a)}
variable (pA : CutEdge v a A → EdgePosition) (pB : CutEdge v a B → EdgePosition)

/-- Normalize two levels to agree at the first endpoint of their
shared directed edge. The presence of the corner inside the first cut
and outside the second then forces strict order at the third vertex. -/
theorem cutFaceLevel_normalized_order_at_third_vertex {f : CoverCell v a 3} {i j k : f.base.val}
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (iA : liftedCellVertex v a f i ∈ A) (iB : liftedCellVertex v a f i ∈ B)
    (jA : liftedCellVertex v a f j ∉ A) (jB : liftedCellVertex v a f j ∉ B)
    (same : pA (faceCrossingEdge v a A iA jA) = pB (faceCrossingEdge v a B iB jB))
    {x : simplex f.base.val} (left : 0 < cutFaceLevel v a pA f x) (right : cutFaceLevel v a pB f x < 0) :
    let vtx := fun l : f.base.val => faceVertex (K := K) l.property
    let F := cutFaceLevel v a pA f
    let G := cutFaceLevel v a pB f
    G (vtx i) * F (vtx j) - F (vtx i) * G (vtx j) = 0 ∧
      0 < G (vtx i) * F (vtx k) - F (vtx i) * G (vtx k) := by
  classical
  let vertex (l : f.base.val) := faceVertex (K := K) l.property
  let F := cutFaceLevel v a pA f
  let G := cutFaceLevel v a pB f
  let D (s : simplex f.base.val) := G (vertex i) * F s - F (vertex i) * G s
  let e := faceCrossingEdge v a A iA jA
  let t : unitInterval := ⟨sideParameter (pA e).val,
    (sideParameter_mem (pA e).property).1.le,(sideParameter_mem (pA e).property).2.le⟩
  have positiveT : 0 < (t : ℝ) := (sideParameter_mem (pA e).property).1
  have zeroF : F (simplexPath (vertex i) (vertex j) t) = 0 :=
    cutFaceLevel_zero_at_face_edge_position v a pA iA jA
  have zeroG : G (simplexPath (vertex i) (vertex j) t) = 0 := by
    have zero := cutFaceLevel_zero_at_face_edge_position v a pB iB jB
    dsimp only at zero
    rw [←same] at zero
    exact zero
  have zeroI : D (vertex i) = 0 := by dsimp only [D]; ring
  have zeroJ : D (vertex j) = 0 := by
    have affine : D (simplexPath (vertex i) (vertex j) t) =
        (1-(t : ℝ)) * D (vertex i) + (t : ℝ) * D (vertex j) := by
      dsimp only [D,F,G]
      rw [cutFaceLevel_simplexPath,cutFaceLevel_simplexPath]
      ring
    change G (vertex i) * F _ - F (vertex i) * G _ = _ at affine
    rw [zeroF,zeroG,mul_zero,mul_zero,sub_zero,zeroI,mul_zero,zero_add] at affine
    exact (mul_eq_zero.mp affine.symm).resolve_left positiveT.ne'
  have all : ({i,j,k} : Finset f.base.val) = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_univ, Fintype.card_coe, f.base.property.2]
    simp [ij,ik,jk]
  have affine : D x = ∑ l : f.base.val, x.val l.val * D (vertex l) := by
    dsimp only [D,F,G]
    rw [cutFaceLevel_eq_sum_faceVertex v a pA f x,cutFaceLevel_eq_sum_faceVertex v a pB f x]
    simp only [Finset.mul_sum,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro l _
    ring
  have reduced : D x = x.val k.val * D (vertex k) := by
    rw [affine,←all]
    simp [ij,ik,jk,zeroI,zeroJ]
  have positive : 0 < D x := sub_pos.mpr
    ((mul_neg_of_pos_of_neg ((cutFaceLevel_vertex v a pA f i).1.mpr iA) right).trans
      (mul_pos ((cutFaceLevel_vertex v a pB f i).1.mpr iB) left))
  rw [reduced] at positive
  refine ⟨zeroJ,show 0 < D (vertex k) from ?_⟩
  by_contra! no
  exact (mul_nonpos_of_nonneg_of_nonpos (x.property.1 k.val) no).not_gt positive

/-- A triangular region inside the first trace and outside the second
at a shared directed endpoint forces strict order of the variations. -/
theorem cutFaceVariation_lt_of_signs_at_shared_endpoint
    {eA : CutEdge v a A} {eB : CutEdge v a B} (agrees : cutEdgesCoincide v a pA pB eA eB)
    {f : CoverCell v a 3} (inc : (cutEdgeCell v a A eA).Incidence f)
    {x : simplex f.base.val} (left : 0 < cutFaceLevel v a pA f x) (right : cutFaceLevel v a pB f x < 0) :
    cutFaceVariation v a pA eA f (sideCoordinate (pA eA)) <
      cutFaceVariation v a pB eB f (sideCoordinate (pA eA)) := by
  classical
  obtain ⟨i,j,first,last⟩ := (cutEdgeCell_incident_iff v a A).mp inc
  have crossedB : eA.val ∈ crossingEdges (liftedGraph v a) B := agrees.1.symm ▸ eB.property
  have iA := first.symm ▸ eA.property.2.1
  have jA := last.symm ▸ eA.property.2.2
  have iB := first.symm ▸ crossedB.2.1
  have jB := last.symm ▸ crossedB.2.2
  have ij : i ≠ j := fun h => jA (h ▸ iA)
  obtain ⟨k,ik,jk⟩ := exists_third_vertex v a f ij
  have eqA : faceCrossingEdge v a A iA jA = eA := Subtype.ext (Prod.ext first last)
  have eqB : faceCrossingEdge v a B iB jB = eB := Subtype.ext ((Prod.ext first last).trans agrees.1)
  have share : pA (faceCrossingEdge v a A iA jA) = pB (faceCrossingEdge v a B iB jB) := by
    rw [eqA,eqB,agrees.2]
  let vertex (l : f.base.val) := faceVertex (K := K) l.property
  let F := cutFaceLevel v a pA f
  let G := cutFaceLevel v a pB f
  let D (s : simplex f.base.val) := G (vertex i) * F s - F (vertex i) * G s
  have zeroI : D (vertex i) = 0 := by dsimp only [D]; ring
  obtain ⟨zeroJ,positiveK⟩ := cutFaceLevel_normalized_order_at_third_vertex v a pA pB ij ik jk
    iA iB jA jB share left right
  change D (vertex j) = 0 at zeroJ
  change 0 < D (vertex k) at positiveK
  have positiveA : 0 < F (vertex i) := (cutFaceLevel_vertex v a pA f i).1.mpr iA
  have positiveB : 0 < G (vertex i) := (cutFaceLevel_vertex v a pB f i).1.mpr iB
  have comparePartner {l m : f.base.val} (lA : liftedCellVertex v a f l ∈ A) (lB : liftedCellVertex v a f l ∈ B)
      (mA : liftedCellVertex v a f m ∉ A) (mB : liftedCellVertex v a f m ∉ B)
      (pos : let r := edgeParam (pB (faceCrossingEdge v a B lB mB))
        0 < (1-(r : ℝ)) * D (vertex l) + (r : ℝ) * D (vertex m)) :
      pB (faceCrossingEdge v a B lB mB) < pA (faceCrossingEdge v a A lA mA) := by
    let r := edgeParam (pB (faceCrossingEdge v a B lB mB))
    let w := simplexPath (vertex l) (vertex m) r
    have affine : D w = (1-(r : ℝ)) * D (vertex l) + (r : ℝ) * D (vertex m) := by
      dsimp only [D,F,G,w]
      rw [cutFaceLevel_simplexPath,cutFaceLevel_simplexPath]
      ring
    have posD : 0 < D w := affine ▸ pos
    have zero : G w = 0 := cutFaceLevel_zero_at_face_edge_position v a pB lB mB
    change 0 < G (vertex i) * F w - F (vertex i) * G w at posD
    rw [zero,mul_zero,sub_zero] at posD
    exact position_lt_of_cutFaceLevel_pos v a pA lA mA ((mul_pos_iff_of_pos_left positiveB).mp posD)
  let s := sideCoordinate (pA eA)
  let c := triangleCorners f.base
  have uv : c i ≠ c j := fun h => ij (c.injective h)
  have uw : c i ≠ c k := fun h => ik (c.injective h)
  have wv : c k ≠ c j := fun h => jk (c.injective h).symm
  let L (r : EdgePosition) := deriv (movingChordLength uv ((DirectedSide.between (c i) (c k) uw).point r)) s
  let R (r : EdgePosition) := deriv (movingChordLength uv ((DirectedSide.between (c k) (c j) wv).point r)) s
  have order : StrictAnti L ∧ StrictAnti R ∧ ∀ x y, R y < L x :=
    (directed_firstVariation uv uw wv s).2.2
  have variationLeft {C : Set (V × Geometry.Schreier.Vertex a)} (p : CutEdge v a C → EdgePosition)
      (hi : liftedCellVertex v a f i ∈ C) (hj : liftedCellVertex v a f j ∉ C)
      (hk : liftedCellVertex v a f k ∉ C) :
      cutFaceVariation v a p (faceCrossingEdge v a C hi hj) f s = L (p (faceCrossingEdge v a C hi hk)) := by
    unfold cutFaceVariation
    rw [cutFaceLength_moveCutEndpoint_eq_movingChordLength v a p hi hj hi hk
      (fun eq => jk (congrArg Prod.snd eq))]
    rfl
  have variationRight {C : Set (V × Geometry.Schreier.Vertex a)} (p : CutEdge v a C → EdgePosition)
      (hi : liftedCellVertex v a f i ∈ C) (hj : liftedCellVertex v a f j ∉ C)
      (hk : liftedCellVertex v a f k ∈ C) :
      cutFaceVariation v a p (faceCrossingEdge v a C hi hj) f s = R (p (faceCrossingEdge v a C hk hj)) := by
    unfold cutFaceVariation
    rw [cutFaceLength_moveCutEndpoint_eq_movingChordLength v a p hi hj hk hj
      (fun eq => ik (congrArg Prod.fst eq))]
    rfl
  change cutFaceVariation v a pA eA f s < cutFaceVariation v a pB eB f s
  rw [←eqA,←eqB]
  by_cases kA : liftedCellVertex v a f k ∈ A <;> by_cases kB : liftedCellVertex v a f k ∈ B
  · rw [variationRight pA iA jA kA,variationRight pB iB jB kB]
    apply order.2.1 (comparePartner kA kB jA jB ?_)
    dsimp only
    rw [zeroJ,mul_zero,add_zero]
    exact mul_pos (sub_pos.mpr (sideParameter_mem (pB (faceCrossingEdge v a B kB jB)).property).2) positiveK
  · rw [variationRight pA iA jA kA,variationLeft pB iB jB kB]
    exact order.2.2 _ _
  · have negativeA : F (vertex k) < 0 := (cutFaceLevel_vertex v a pA f k).2.mpr kA
    have positiveAtK : 0 < G (vertex k) := (cutFaceLevel_vertex v a pB f k).1.mpr kB
    exact ((sub_neg.mpr ((mul_neg_of_pos_of_neg positiveB negativeA).trans
      (mul_pos positiveA positiveAtK))).not_gt positiveK).elim
  · rw [variationLeft pA iA jA kA,variationLeft pB iB jB kB]
    apply order.1 (comparePartner iA iB kA kB ?_)
    dsimp only
    rw [zeroI,mul_zero,zero_add]
    exact mul_pos (sideParameter_mem (pB (faceCrossingEdge v a B iB kB)).property).1 positiveK

private theorem exists_signs_between_ordered_positions {f : CoverCell v a 3} {i j : f.base.val}
    (iA : liftedCellVertex v a f i ∈ A) (iB : liftedCellVertex v a f i ∈ B)
    (jA : liftedCellVertex v a f j ∉ A) (jB : liftedCellVertex v a f j ∉ B)
    (ordered : pB (faceCrossingEdge v a B iB jB) < pA (faceCrossingEdge v a A iA jA)) :
    ∃ x : simplex f.base.val, 0 < cutFaceLevel v a pA f x ∧ cutFaceLevel v a pB f x < 0 := by
  let eA := faceCrossingEdge v a A iA jA
  let eB := faceCrossingEdge v a B iB jB
  have lt : sideParameter (pB eB).val < sideParameter (pA eA).val :=
    sideParameter_strictMonoOn (pB eB).property (pA eA).property ordered
  let u := (sideParameter (pA eA).val + sideParameter (pB eB).val) / 2
  have ha := sideParameter_mem (pA eA).property
  have hb := sideParameter_mem (pB eB).property
  let t : unitInterval := ⟨u, by dsimp [u]; linarith only [ha.1, hb.1],
    by dsimp [u]; linarith only [ha.2, hb.2]⟩
  let x := simplexPath (faceVertex (K := K) i.property) (faceVertex (K := K) j.property) t
  have distinct : i ≠ j := fun h => jA (h ▸ iA)
  let edge := liftedCellVertex_adj v a distinct
  refine ⟨x, (cutFaceLevel_sign_eq_cutGraphEdgeLevel v a pA edge t).1.mpr ?_,
    (cutFaceLevel_sign_eq_cutGraphEdgeLevel v a pB edge t).2.mpr ?_⟩
  · simp only [cutGraphEdgeLevel, dite_eq_left iA, dite_eq_right jA, sub_pos]
    change u < sideParameter (pA eA).val
    dsimp [u]
    linarith only [lt]
  · simp only [cutGraphEdgeLevel, dite_eq_left iB, dite_eq_right jB, sub_neg]
    change sideParameter (pB eB).val < u
    dsimp [u]
    linarith only [lt]

/-- Strictly smaller variation at a common directed endpoint forces a
point of the incident triangle inside the first cut and outside the second. -/
theorem exists_signs_of_cutFaceVariation_lt_at_shared_endpoint
    {eA : CutEdge v a A} {eB : CutEdge v a B} (agrees : cutEdgesCoincide v a pA pB eA eB)
    {f : CoverCell v a 3} (inc : (cutEdgeCell v a A eA).Incidence f)
    (strict : cutFaceVariation v a pA eA f (sideCoordinate (pA eA)) <
      cutFaceVariation v a pB eB f (sideCoordinate (pA eA))) :
    ∃ x : simplex f.base.val, 0 < cutFaceLevel v a pA f x ∧ cutFaceLevel v a pB f x < 0 := by
  classical
  by_contra noSigns
  obtain ⟨i,j,first,last⟩ := (cutEdgeCell_incident_iff v a A).mp inc
  have crossedB : eA.val ∈ crossingEdges (liftedGraph v a) B := agrees.1.symm ▸ eB.property
  have iA := first.symm ▸ eA.property.2.1
  have jA := last.symm ▸ eA.property.2.2
  have iB := first.symm ▸ crossedB.2.1
  have jB := last.symm ▸ crossedB.2.2
  have ij : i ≠ j := fun h => jA (h ▸ iA)
  obtain ⟨k,ik,jk⟩ := exists_third_vertex v a f ij
  have eqA : faceCrossingEdge v a A iA jA = eA := Subtype.ext (Prod.ext first last)
  have eqB : faceCrossingEdge v a B iB jB = eB := Subtype.ext ((Prod.ext first last).trans agrees.1)
  have incB : (cutEdgeCell v a B eB).Incidence f := eqB ▸ faceCrossingEdge_incident v a B iB jB
  have noReverse : ¬ ∃ x : simplex f.base.val, 0 < cutFaceLevel v a pB f x ∧ cutFaceLevel v a pA f x < 0 := by
    rintro ⟨x, positive, negative⟩
    have reverse := cutFaceVariation_lt_of_signs_at_shared_endpoint v a pB pA
      (cutEdgesCoincide_symm v a agrees) incB positive negative
    rw [← agrees.2] at reverse
    exact (lt_asymm strict reverse)
  have samePosition {l m : f.base.val} (lA : liftedCellVertex v a f l ∈ A) (lB : liftedCellVertex v a f l ∈ B)
      (mA : liftedCellVertex v a f m ∉ A) (mB : liftedCellVertex v a f m ∉ B) :
      pA (faceCrossingEdge v a A lA mA) = pB (faceCrossingEdge v a B lB mB) := by
    apply le_antisymm
    · exact le_of_not_gt (fun h => noSigns (exists_signs_between_ordered_positions v a pA pB lA lB mA mB h))
    · exact le_of_not_gt (fun h => noReverse (exists_signs_between_ordered_positions v a pB pA lB lA mB mA h))
  change cutFaceVariation v a pA eA f (sideCoordinate (pA eA)) <
    cutFaceVariation v a pB eB f (sideCoordinate (pA eA)) at strict
  rw [← eqA, ← eqB] at strict
  unfold cutFaceVariation at strict
  by_cases kA : liftedCellVertex v a f k ∈ A <;> by_cases kB : liftedCellVertex v a f k ∈ B
  · rw [cutFaceLength_moveCutEndpoint_eq_movingChordLength v a pA iA jA kA jA
      (fun eq => ik (congrArg Prod.fst eq)),
      cutFaceLength_moveCutEndpoint_eq_movingChordLength v a pB iB jB kB jB
        (fun eq => ik (congrArg Prod.fst eq))] at strict
    simp only [faceCrossingPoint, samePosition kA kB jA jB] at strict
    exact lt_irrefl _ strict
  · exact noSigns ⟨faceVertex k.property, (cutFaceLevel_vertex v a pA f k).1.mpr kA,
      (cutFaceLevel_vertex v a pB f k).2.mpr kB⟩
  · exact noReverse ⟨faceVertex k.property, (cutFaceLevel_vertex v a pB f k).1.mpr kB,
      (cutFaceLevel_vertex v a pA f k).2.mpr kA⟩
  · rw [cutFaceLength_moveCutEndpoint_eq_movingChordLength v a pA iA jA iA kA
      (fun eq => jk (congrArg Prod.snd eq)),
      cutFaceLength_moveCutEndpoint_eq_movingChordLength v a pB iB jB iB kB
        (fun eq => jk (congrArg Prod.snd eq))] at strict
    simp only [faceCrossingPoint, samePosition iA iB kA kB] at strict
    exact lt_irrefl _ strict

private theorem not_between_shared_cuts_on_edge {eA : CutEdge v a A} {eB : CutEdge v a B}
    (agrees : cutEdgesCoincide v a pA pB eA eB) (t : unitInterval) :
    ¬ (liftedEdgePoint v a eA.property.1 t ∈ cutGeodesicSide v a pA true ∩ cutGeodesicSide v a pB false) := by
  intro h
  have sideA : 0 < cutGraphEdgeLevel v a pA eA.property.1 t :=
    (realize_mem_cutGeodesicSide_iff v a pA true (.edge eA.property.1) t).mp h.1
  have same := liftedEdgePoint_congr v a eA.property.1 eB.property.1 agrees.1 t
  have onB : liftedEdgePoint v a eB.property.1 t ∈ cutGeodesicSide v a pB false := same ▸ h.2
  have sideB : cutGraphEdgeLevel v a pB eB.property.1 t < 0 :=
    (realize_mem_cutGeodesicSide_iff v a pB false (.edge eB.property.1) t).mp onB
  have levelA : cutGraphEdgeLevel v a pA eA.property.1 t = sideParameter (pA eA).val - (t : ℝ) := by
    simp only [cutGraphEdgeLevel,dite_eq_left eA.property.2.1,dite_eq_right eA.property.2.2]
  have levelB : cutGraphEdgeLevel v a pB eB.property.1 t = sideParameter (pB eB).val - (t : ℝ) := by
    simp only [cutGraphEdgeLevel,dite_eq_left eB.property.2.1,dite_eq_right eB.property.2.2]
  rw [levelA,agrees.2] at sideA
  rw [levelB] at sideB
  exact sideA.not_gt sideB

variable {A₁ B₁ : Set (V × Geometry.Schreier.Vertex (1 : G))}
variable (qA : CutEdge v 1 A₁ → EdgePosition) (qB : CutEdge v 1 B₁ → EdgePosition)

local notation "Ω" => (cutGeodesicTrace v 1 qA ∪ cutGeodesicTrace v 1 qB)ᶜ

/-- If locally shortest cuts share a directed endpoint but have different
other endpoints in one incident triangle, all four geometric corners
are nonempty. -/
theorem LocallyShortestRegularCut.nonempty_geodesic_corners_at_directed_contact
    (minA : LocallyShortestRegularCut v A₁ qA) (minB : LocallyShortestRegularCut v B₁ qB)
    {eA : CutEdge v 1 A₁} {eB : CutEdge v 1 B₁} (agrees : cutEdgesCoincide v 1 qA qB eA eB)
    {f : CoverCell v (1 : G) 3} (inc : (cutEdgeCell v 1 A₁ eA).Incidence f)
    (different : ¬ ∃ (dA : CutEdge v 1 A₁) (dB : CutEdge v 1 B₁),
      (cutEdgeCell v 1 A₁ dA).Incidence f ∧ (cutEdgeCell v 1 B₁ dB).Incidence f ∧
      dA ≠ eA ∧ dB ≠ eB ∧ cutEdgesCoincide v 1 qA qB dA dB) :
    ∀ i j : Bool, (cutGeodesicSide v 1 qA i ∩ cutGeodesicSide v 1 qB j).Nonempty := by
  obtain ⟨⟨fA, hA, ltA⟩, ⟨fB, hB, ltB⟩⟩ :=
    LocallyShortestRegularCut.opposite_variations_at_common_endpoint v minA minB agrees inc different
  have incA : (cutEdgeCell v 1 A₁ eA).Incidence fA := (mem_regularCutEdgeFaces_iff v eA fA).mp hA
  have incB : (cutEdgeCell v 1 B₁ eB).Incidence fB := (mem_regularCutEdgeFaces_iff v eB fB).mp
    (regularCutEdgeFaces_congr v eA eB agrees.1 ▸ hB)
  have switched := cutEdgesCoincide_symm v 1 agrees
  obtain ⟨x, xA, xB⟩ := exists_signs_of_cutFaceVariation_lt_at_shared_endpoint v 1 qA qB agrees incA ltA
  obtain ⟨y, yB, yA⟩ := exists_signs_of_cutFaceVariation_lt_at_shared_endpoint v 1 qB qA switched incB
    (by rwa [← agrees.2])
  have onB : eA.val ∈ crossingEdges (liftedGraph v 1) B₁ := agrees.1.symm ▸ eB.property
  intro i j
  cases i <;> cases j
  · exact ⟨(fiberAtVertex v 1 eA.val.2.1 eA.val.2.2).val,
      (vertex_mem_cutGeodesicSide_iff v 1 qA false eA.val.2).mpr eA.property.2.2,
      (vertex_mem_cutGeodesicSide_iff v 1 qB false eA.val.2).mpr onB.2.2⟩
  · exact ⟨(CutChart.face fB).realize y, (realize_mem_cutGeodesicSide_iff v 1 qA false (.face fB) y).mpr yA,
      (realize_mem_cutGeodesicSide_iff v 1 qB true (.face fB) y).mpr yB⟩
  · exact ⟨(CutChart.face fA).realize x, (realize_mem_cutGeodesicSide_iff v 1 qA true (.face fA) x).mpr xA,
      (realize_mem_cutGeodesicSide_iff v 1 qB false (.face fA) x).mpr xB⟩
  · exact ⟨(fiberAtVertex v 1 eA.val.1.1 eA.val.1.2).val,
      (vertex_mem_cutGeodesicSide_iff v 1 qA true eA.val.1).mpr eA.property.2.1,
      (vertex_mem_cutGeodesicSide_iff v 1 qB true eA.val.1).mpr onB.2.1⟩

/-- At a shared directed edge a component in the difference corner
must enter an incident triangle with strict variation order. -/
theorem LocallyShortestRegularCut.no_compact_closure_at_active_shared_directed_edge
    (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    (minA : LocallyShortestRegularCut v A₁ qA) (minB : LocallyShortestRegularCut v B₁ qB)
    {eA : CutEdge v 1 A₁} {eB : CutEdge v 1 B₁} (agrees : cutEdgesCoincide v 1 qA qB eA eB)
    {x z : CosetCover v (1 : G)}
    (sideA : connectedComponentIn Ω x ⊆ cutGeodesicSide v 1 qA true)
    (sideB : connectedComponentIn Ω x ⊆ cutGeodesicSide v 1 qB false)
    (left : activeVertex v 1 z eA.val.1) (right : activeVertex v 1 z eA.val.2)
    (near : z ∈ closure (connectedComponentIn Ω x)) :
    ¬ IsCompact (closure (connectedComponentIn Ω x)) := by
  let U : Set (CosetCover v (1 : G)) :=
    {y | activeVertex v 1 y eA.val.1} ∩ {y | activeVertex v 1 y eA.val.2}
  have openU : IsOpen U := (isOpen_activeVertex v 1 eA.val.1).inter (isOpen_activeVertex v 1 eA.val.2)
  obtain ⟨y,inU,hy⟩ := mem_closure_iff.mp near U openU ⟨left,right⟩
  obtain ⟨c,t,rfl⟩ := exists_cutChart_realization v 1 dim y
  have first := CutChart.hasVertex_of_active (t := t) (show activeVertex v 1 (c.realize t) eA.val.1 from inU.1)
  have last := CutChart.hasVertex_of_active (t := t) (show activeVertex v 1 (c.realize t) eA.val.2 from inU.2)
  cases c with
  | vertex u =>
    exact (eA.property.1.ne ((show eA.val.1 = u from first).trans (show eA.val.2 = u from last).symm)).elim
  | @edge u w adj =>
    change unitInterval at t
    have off (r : unitInterval) (eq : liftedEdgePoint v 1 adj t = liftedEdgePoint v 1 eA.property.1 r) : False := by
      apply not_between_shared_cuts_on_edge v 1 qA qB agrees r
      exact eq ▸ ⟨sideA hy,sideB hy⟩
    rcases (show eA.val.1 = u ∨ eA.val.1 = w from first) with i | i <;>
      rcases (show eA.val.2 = u ∨ eA.val.2 = w from last) with j | j
    · exact (eA.property.1.ne (i.trans j.symm)).elim
    · exact (off t (liftedEdgePoint_congr v 1 adj eA.property.1 (Prod.ext i.symm j.symm) t)).elim
    · have same := liftedEdgePoint_congr v 1 adj.symm eA.property.1 (Prod.ext i.symm j.symm) (reversedParameter t)
      exact (off _ ((liftedEdgePoint_reverse v 1 adj t).symm.trans same)).elim
    · exact (eA.property.1.ne (i.trans j.symm)).elim
  | face f =>
    have inc : (cutEdgeCell v 1 A₁ eA).Incidence f :=
      (cutEdgeCell_incident_iff v 1 A₁).mpr ⟨⟨eA.val.1.1,first.member⟩,⟨eA.val.2.1,last.member⟩,
        Prod.ext rfl first.sheet,Prod.ext rfl last.sheet⟩
    have inA : 0 < cutFaceLevel v 1 qA f t :=
      (realize_mem_cutGeodesicSide_iff v 1 qA true (.face f) t).mp (sideA hy)
    have offB : cutFaceLevel v 1 qB f t < 0 :=
      (realize_mem_cutGeodesicSide_iff v 1 qB false (.face f) t).mp (sideB hy)
    have strict := cutFaceVariation_lt_of_signs_at_shared_endpoint v 1 qA qB agrees inc inA offB
    have region : (CutChart.face f).realize t ∈ cutDifferenceInTriangle v qA qB f := ⟨t,inA,offB,rfl⟩
    rw [connectedComponentIn_eq hy]
    exact no_compact_difference_component_closure v qA qB
      (LocallyShortestRegularCut.infinite_contact_component v qA qB minA minB agrees inc strict) region

end

end WellNestedWordProblem.AnnulusSplitting.Tracks

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.cutFaceLevel_eq_sum_faceVertex
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.cutFaceLevel_normalized_order_at_third_vertex
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.cutFaceVariation_lt_of_signs_at_shared_endpoint
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.exists_signs_of_cutFaceVariation_lt_at_shared_endpoint
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.LocallyShortestRegularCut.nonempty_geodesic_corners_at_directed_contact
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.LocallyShortestRegularCut.no_compact_closure_at_active_shared_directed_edge
