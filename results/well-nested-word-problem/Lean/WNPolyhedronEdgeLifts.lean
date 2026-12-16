/-
The affine paths and the monodromy calculation in a star are adapted from
OpenAI math, commit 231fff3d84657fd4e36282e32c099d048bbe6b68,
lean/OAI/Geometry/HyperbolicGroups/{FinitePolyhedronPaths,FinitePolyhedronMonodromy}.lean.
Licensed under Apache-2.0. See licenses/LICENSE-OpenAI-Math.
The fiber is a discrete right action and the edge is traversed in two halves.
-/
import WNExternalOpenAIPolyhedron
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Homotopy.Lifting

namespace WNExternal.OpenAI.Polyhedron

open Set
open scoped Topology

noncomputable section

variable {V : Type*} [Fintype V] {K : AbstractSimplicialComplex V}

@[simp] lemma vertex_coordinate_self (a : V) : (vertex K a).val a = 1 := by
  classical
  simp [vertex]

private lemma vertex_coordinate_of_ne {a b : V} (different : b ≠ a) :
    (vertex K a).val b = 0 := by
  classical
  simp [vertex, different]

theorem vertex_injective (K : AbstractSimplicialComplex V) : Function.Injective (vertex K) := by
  classical
  intro a b eq
  by_contra ne
  have value := congrArg (fun x : Carrier K => x.val a) eq
  simp [vertex, ne] at value

/-- The straight line joining two points of a specified face. -/
private def facePath {s : Finset V} (face : s ∈ K.faces) {x y : Carrier K}
    (hx : x.val ∈ simplex s) (hy : y.val ∈ simplex s) : Path x y where
  toFun t := ⟨Path.segment x.val y.val t, simplex_subset_carrier K face
    ((simplex_convex s).segment_subset hx hy (Path.range_segment x.val y.val ▸ mem_range_self t))⟩
  continuous_toFun := (Path.segment x.val y.val).continuous.subtype_mk _
  source' := Subtype.ext (Path.segment x.val y.val).source
  target' := Subtype.ext (Path.segment x.val y.val).target

private lemma facePath_mem {s : Finset V} (face : s ∈ K.faces) {x y : Carrier K}
    (hx : x.val ∈ simplex s) (hy : y.val ∈ simplex s) (t : unitInterval) :
    (facePath face hx hy t).val ∈ simplex s :=
  (simplex_convex s).segment_subset hx hy (Path.range_segment x.val y.val ▸ mem_range_self t)

private lemma facePath_mem_openStar {s : Finset V} (face : s ∈ K.faces) {x y : Carrier K}
    (hx : x.val ∈ simplex s) (hy : y.val ∈ simplex s)
    {a : V} (xa : x ∈ openStar K a) (ya : y ∈ openStar K a) (t : unitInterval) :
    facePath face hx hy t ∈ openStar K a := by
  change 0 < x.val a at xa
  change 0 < y.val a at ya
  change 0 < (AffineMap.lineMap x.val y.val (t : ℝ)) a
  rw [AffineMap.lineMap_apply_module]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  by_cases zero : (t : ℝ) = 0
  · simpa [zero] using xa
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr t.prop.2) xa.le)
      (mul_pos (lt_of_le_of_ne t.prop.1 (Ne.symm zero)) ya)

private def half : unitInterval := ⟨1/2, by norm_num, by norm_num⟩

variable [DecidableEq V]

/-- The common midpoint of the two half paths in an edge. -/
def edgeMid {a b : V} (edge : {a,b} ∈ K.faces) : Carrier K :=
  facePath edge (vertex_mem_simplex K (v := a) (by simp))
    (vertex_mem_simplex K (v := b) (by simp)) half

private lemma edgeMid_mem_face {a b : V} (edge : {a,b} ∈ K.faces) :
    (edgeMid edge).val ∈ simplex {a,b} :=
  facePath_mem edge _ _ half

private lemma edgeMid_mem_openStar {a b c : V} (edge : {a,b} ∈ K.faces)
    (incident : c ∈ ({a,b} : Finset V)) : edgeMid edge ∈ openStar K c := by
  change 0 < (AffineMap.lineMap (vertex K a).val (vertex K b).val (1/2 : ℝ)) c
  rw [AffineMap.lineMap_apply_module]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have nonneg_a := (vertex K a).property.1 c
  have nonneg_b := (vertex K b).property.1 c
  simp only [Finset.mem_insert, Finset.mem_singleton] at incident
  rcases incident with rfl | rfl
  · rw [vertex_coordinate_self]
    linarith
  · rw [vertex_coordinate_self]
    linarith

private def firstHalf {a b : V} (edge : {a,b} ∈ K.faces) : Path (vertex K a) (edgeMid edge) :=
  facePath edge (vertex_mem_simplex K (by simp)) (edgeMid_mem_face edge)

private def secondHalf {a b : V} (edge : {a,b} ∈ K.faces) : Path (vertex K b) (edgeMid edge) :=
  facePath edge (vertex_mem_simplex K (by simp)) (edgeMid_mem_face edge)

/-- Traverse an edge by joining its endpoint stars at the midpoint. -/
def edgePath {a b : V} (edge : {a,b} ∈ K.faces) : Path (vertex K a) (vertex K b) :=
  (firstHalf edge).trans (secondHalf edge).symm

def faceInclusion {s : Finset V} (face : s ∈ K.faces) : C(simplex s, Carrier K) :=
  ⟨fun x => ⟨x.val, simplex_subset_carrier K face x.property⟩,
    continuous_subtype_val.subtype_mk _⟩

def faceVertex {s : Finset V} {a : V} (incidence : a ∈ s) : simplex s :=
  ⟨(vertex K a).val, vertex_mem_simplex K incidence⟩

omit [DecidableEq V] in
/-- A point in an open star lies in a face only if the center is a vertex of that face. -/
lemma mem_face_of_openStar {s : Finset V} {a : V} {x : Carrier K}
    (ha : x ∈ openStar K a) (hx : x.val ∈ simplex s) : a ∈ s := by
  by_contra outside
  exact (ne_of_gt ha) (hx.2.2 a outside)

omit [DecidableEq V] in
lemma vertex_mem_openStar (a : V) : vertex K a ∈ openStar K a := by
  change 0 < (vertex K a).val a
  rw [vertex_coordinate_self]
  exact zero_lt_one

omit [DecidableEq V] in
private lemma exists_face_at (x : Carrier K) : ∃ s ∈ K.faces, x.val ∈ simplex s := by
  obtain ⟨s, hs, vanish⟩ := x.property.2.2
  exact ⟨s, hs, x.property.1, x.property.2.1, vanish⟩

/-- The line segment from the center of an open star to a point in that star. -/
def radialPath {a : V} {x : Carrier K} (hx : x ∈ openStar K a) : Path (vertex K a) x :=
  let h := (exists_face_at x).choose_spec
  facePath h.1 (vertex_mem_simplex K (mem_face_of_openStar hx h.2)) h.2

omit [DecidableEq V] in
lemma radialPath_val {a : V} {x : Carrier K} (hx : x ∈ openStar K a) (t : unitInterval) :
    (radialPath hx t).val = Path.segment (vertex K a).val x.val t := rfl

omit [DecidableEq V] in
lemma radialPath_mem_openStar {a : V} {x : Carrier K}
    (hx : x ∈ openStar K a) (t : unitInterval) : radialPath hx t ∈ openStar K a := by
  let hs := (exists_face_at x).choose_spec
  exact facePath_mem_openStar hs.1 (vertex_mem_simplex K (mem_face_of_openStar hx hs.2)) hs.2
    (vertex_mem_openStar a) hx t

omit [DecidableEq V] in
lemma radialPath_mem_simplex {a : V} {x : Carrier K} {s : Finset V}
    (hx : x ∈ openStar K a) (hs : x.val ∈ simplex s) (t : unitInterval) :
    (radialPath hx t).val ∈ simplex s := by
  rw [radialPath_val]
  exact (simplex_convex s).segment_subset (vertex_mem_simplex K (mem_face_of_openStar hx hs)) hs
    (Path.range_segment (vertex K a).val x.val ▸ mem_range_self t)

lemma edgePath_mem_face {a b : V} (edge : {a,b} ∈ K.faces) (t : unitInterval) :
    (edgePath edge t).val ∈ simplex {a,b} := by
  rw [edgePath, Path.trans_apply]
  split
  · exact facePath_mem edge (vertex_mem_simplex K (v := a) (by simp)) (edgeMid_mem_face edge) _
  · exact facePath_mem edge (vertex_mem_simplex K (v := b) (by simp)) (edgeMid_mem_face edge) _

namespace Voltage

variable {G A : Type*} [Group G] [MulAction Gᵐᵒᵖ A] [TopologicalSpace A]
  [DiscreteTopology A] (v : Voltage K G)

private def inChart (a : V) (x : Carrier K) (s : A) : v.TotalSpace (A := A) :=
  ((v.core (A := A)).localTriv a).toOpenPartialHomeomorph.symm (x,s)

private def chartFiber (a : V) (x : Carrier K) (s : A) : v.proj (A := A) ⁻¹' {x} :=
  ⟨v.inChart a x s,rfl⟩

/-- The point over a vertex with the given fiber coordinate. -/
def vertexFiber (a : V) (s : A) : v.proj (A := A) ⁻¹' {vertex K a} :=
  ⟨⟨vertex K a,s⟩,rfl⟩

private lemma totalSpace_ext {x y : v.TotalSpace (A := A)} (base : v.proj x = v.proj y)
    (fiber : x.snd = y.snd) : x = y := by
  cases x
  cases y
  cases base
  cases fiber
  rfl

private lemma indexAt_vertex (a : V) : (v.core (A := A)).indexAt (vertex K a) = a := by
  classical
  by_contra different
  have inStar := (v.core (A := A)).mem_baseSet_at (vertex K a)
  change 0 < (vertex K a).val ((v.core (A := A)).indexAt (vertex K a)) at inStar
  rw [vertex_coordinate_of_ne different] at inStar
  exact (lt_irrefl 0) inStar

private lemma chartFiber_vertex (a : V) (s : A) :
    v.chartFiber a (vertex K a) s = v.vertexFiber a s := by
  apply Subtype.ext
  apply v.totalSpace_ext
  · rfl
  · change rightAct (v.value a ((v.core (A := A)).indexAt (vertex K a))) s = s
    rw [v.indexAt_vertex a, v.self, rightAct_one]

private lemma chartFiber_change (x : Carrier K) {a b : V}
    (ha : x ∈ openStar K a) (hb : x ∈ openStar K b) (s : A) :
    v.chartFiber b x (rightAct (v.value a b) s) = v.chartFiber a x s := by
  apply Subtype.ext
  apply v.totalSpace_ext
  · rfl
  · let c := (v.core (A := A)).indexAt x
    change rightAct (v.value b c) (rightAct (v.value a b) s) = rightAct (v.value a c) s
    rw [← rightAct_mul, v.triangle a b c (triangle_of_positive K x ha hb (v.core.mem_baseSet_at x))]

private def liftInChart {x y : Carrier K} (a : V) (p : Path x y)
    (hp : ∀ t, p t ∈ openStar K a) (s : A) :
    Path (v.inChart a x s) (v.inChart a y s) where
  toFun t := v.inChart a (p t) s
  continuous_toFun := ((v.core (A := A)).localTriv a).toOpenPartialHomeomorph.continuousOn_symm
    |>.comp_continuous (p.continuous.prodMk continuous_const)
      (fun t => ((v.core (A := A)).localTriv a).mem_target.mpr (hp t))
  source' := by rw [p.source]
  target' := by rw [p.target]

private lemma monodromy_inChart {x y : Carrier K} (a : V) (p : Path x y)
    (hp : ∀ t, p t ∈ openStar K a) (s : A) :
    v.isCoveringMap.monodromy (.mk p) (v.chartFiber a x s) = v.chartFiber a y s := by
  apply v.isCoveringMap.monodromy_eq_of_map_eq (.mk (v.liftInChart a p hp s))
  rfl

private lemma monodromy_symm {x y : Carrier K} (p : Path.Homotopic.Quotient x y)
    (e : v.proj (A := A) ⁻¹' {x}) :
    v.isCoveringMap.monodromy p.symm (v.isCoveringMap.monodromy p e) = e := by
  rw [← v.isCoveringMap.monodromy_trans_apply, Path.Homotopic.Quotient.trans_symm,
    v.isCoveringMap.monodromy_refl]
  rfl

/-- A lift of a geometric edge acts on the fiber by its edge label. -/
theorem monodromy_edgePath {a b : V} (edge : {a,b} ∈ K.faces) (s : A) :
    v.isCoveringMap.monodromy (.mk (edgePath edge)) (v.vertexFiber a s) =
      v.vertexFiber b (rightAct (v.value a b) s) := by
  have ha := edgeMid_mem_openStar edge (c := a) (by simp)
  have hb := edgeMid_mem_openStar edge (c := b) (by simp)
  have memLeft (t : unitInterval) : firstHalf edge t ∈ openStar K a :=
    facePath_mem_openStar edge _ _ (by simp [openStar]) ha t
  have memRight (t : unitInterval) : secondHalf edge t ∈ openStar K b :=
    facePath_mem_openStar edge _ _ (by simp [openStar]) hb t
  rw [edgePath, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    v.isCoveringMap.monodromy_trans_apply, ← v.chartFiber_vertex a s,
    v.monodromy_inChart a (firstHalf edge) memLeft s, ← v.chartFiber_change (edgeMid edge) ha hb s,
    ← v.monodromy_inChart b (secondHalf edge) memRight, v.monodromy_symm, v.chartFiber_vertex]

/-- Lift a closed face from a given sheet at one of its vertices. The
triangle relations agree on overlaps of the open stars within that face. -/
def liftFace {cell : Finset V} (face : cell ∈ K.faces) {root : V} (hr : root ∈ cell)
    (s : A) : C(simplex cell, v.TotalSpace (A := A)) where
  toFun x := v.inChart root (faceInclusion face x) s
  continuous_toFun := by
    let e := faceInclusion face
    let index (x : simplex cell) := (v.core (A := A)).indexAt (e x)
    have indexInFace (x : simplex cell) : index x ∈ cell := by
      by_contra outside
      have positive := (v.core (A := A)).mem_baseSet_at (e x)
      change 0 < x.val (index x) at positive
      rw [x.property.2.2 _ outside] at positive
      exact (lt_irrefl 0) positive
    apply continuous_iff_continuousAt.mpr
    intro x
    let b := index x
    let star := e ⁻¹' openStar K b
    have chartContinuous : ContinuousOn
        (fun y => v.inChart b (e y) (rightAct (v.value root b) s)) star :=
      ((v.core (A := A)).localTriv b).toOpenPartialHomeomorph.continuousOn_symm.comp
        (e.continuous.prodMk continuous_const).continuousOn
        (fun _ hy => ((v.core (A := A)).localTriv b).mem_target.mpr hy)
    have here : x ∈ star := (v.core (A := A)).mem_baseSet_at (e x)
    refine (chartContinuous.congr ?_).continuousAt
      (((openStar_isOpen K b).preimage e.continuous).mem_nhds here)
    intro y _
    have cellFace : {root,b,index y} ∈ K.faces := by
      refine (K.isRelLowerSet_faces face).2 ?_ (by simp)
      intro c member
      simp only [Finset.mem_insert, Finset.mem_singleton] at member
      rcases member with rfl | rfl | rfl
      · exact hr
      · exact indexInFace x
      · exact indexInFace y
    apply v.totalSpace_ext
    · rfl
    · change rightAct (v.value root (index y)) s =
        rightAct (v.value b (index y)) (rightAct (v.value root b) s)
      rw [← rightAct_mul, v.triangle root b (index y) cellFace]

@[simp] theorem liftFace_proj {cell : Finset V} (face : cell ∈ K.faces)
    {root : V} (hr : root ∈ cell) (s : A) (x : simplex cell) :
    v.proj (v.liftFace face hr s x) = faceInclusion face x := rfl

theorem liftFace_vertex {cell : Finset V} (face : cell ∈ K.faces)
    {root a : V} (hr : root ∈ cell) (ha : a ∈ cell) (s : A) :
    v.liftFace face hr s (faceVertex (K := K) ha) =
      (v.vertexFiber a (rightAct (v.value root a) s)).val := by
  apply v.totalSpace_ext
  · rfl
  · change rightAct (v.value root ((v.core (A := A)).indexAt (vertex K a))) s =
      rightAct (v.value root a) s
    rw [v.indexAt_vertex]

end Voltage

end

end WNExternal.OpenAI.Polyhedron
