import WNPolyhedronEdgeLifts
import Mathlib.Analysis.Convex.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-! Basic homotopies between paths in open stars and individual simplices. -/

namespace WNExternal.OpenAI.Polyhedron

open Set
open scoped Topology

noncomputable section

variable {V : Type*} [Fintype V] {K : AbstractSimplicialComplex V}

private lemma trans_mem {X : Type*} [TopologicalSpace X] {x y z : X} {s : Set X}
    {p : Path x y} {q : Path y z} (hp : ∀ t, p t ∈ s) (hq : ∀ t, q t ∈ s)
    (t : unitInterval) : (p.trans q) t ∈ s := by
  rw [Path.trans_apply]
  split
  · exact hp _
  · exact hq _

/-- Open stars contract along the radial paths to their centers. -/
theorem openStar_contractible (a : V) : ContractibleSpace (openStar K a) := by
  apply (contractible_iff_id_nullhomotopic _).mpr
  refine ⟨⟨vertex K a, vertex_mem_openStar a⟩, ContinuousMap.Homotopic.symm ⟨?_⟩⟩
  refine
    { toFun := fun z => ⟨radialPath z.2.property z.1, radialPath_mem_openStar z.2.property z.1⟩
      continuous_toFun := ?_
      map_zero_left := fun x => Subtype.ext (radialPath x.property).source
      map_one_left := fun x => Subtype.ext (radialPath x.property).target }
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  change Continuous (fun z : unitInterval × openStar K a =>
    AffineMap.lineMap (vertex K a).val z.2.val.val (z.1 : ℝ))
  simp_rw [AffineMap.lineMap_apply_module]
  fun_prop

/-- Restrict two paths to a simply connected subset and compare them there. -/
private lemma homotopic_of_mem {X : Type*} [TopologicalSpace X] {s : Set X}
    [SimplyConnectedSpace s] {x y : X} (p q : Path x y)
    (hp : ∀ t, p t ∈ s) (hq : ∀ t, q t ∈ s) : p.Homotopic q := by
  let x' : s := ⟨x, p.source ▸ hp 0⟩
  let y' : s := ⟨y, p.target ▸ hp 1⟩
  let restrict (r : Path x y) (hr : ∀ t, r t ∈ s) : Path x' y' :=
    { toFun := fun t => ⟨r t, hr t⟩
      continuous_toFun := r.continuous.subtype_mk _
      source' := Subtype.ext r.source
      target' := Subtype.ext r.target }
  let incl : C(s, X) := ⟨Subtype.val, continuous_subtype_val⟩
  exact (SimplyConnectedSpace.paths_homotopic (restrict p hp) (restrict q hq)).map incl

theorem path_homotopic_via_star_center {a : V} {x y : Carrier K} {p : Path x y}
    (hx : x ∈ openStar K a) (hy : y ∈ openStar K a) (hp : ∀ t, p t ∈ openStar K a) :
    p.Homotopic ((radialPath hx).symm.trans (radialPath hy)) := by
  let _ := openStar_contractible (K := K) a
  exact homotopic_of_mem p _ hp
    (trans_mem (fun _ => radialPath_mem_openStar hx _) (radialPath_mem_openStar hy))

@[simp] theorem radialPath_center (a : V) :
    radialPath (vertex_mem_openStar (K := K) a) = Path.refl (vertex K a) := by
  apply Path.ext
  funext t
  apply Subtype.ext
  rw [radialPath_val, Path.segment_same]
  rfl

private lemma homotopic_in_face {s : Finset V} (face : s ∈ K.faces)
    {x y : Carrier K} (p q : Path x y)
    (hp : ∀ t, (p t).val ∈ simplex s) (hq : ∀ t, (q t).val ∈ simplex s) :
    p.Homotopic q := by
  have hx : x.val ∈ simplex s := by simpa only [p.source] using hp 0
  have hy : y.val ∈ simplex s := by simpa only [p.target] using hp 1
  let x' : simplex s := ⟨x.val, hx⟩
  let y' : simplex s := ⟨y.val, hy⟩
  let restrict (r : Path x y) (hr : ∀ t, (r t).val ∈ simplex s) : Path x' y' :=
    { toFun := fun t => ⟨(r t).val, hr t⟩
      continuous_toFun := (continuous_subtype_val.comp r.continuous).subtype_mk _
      source' := Subtype.ext (congrArg (fun z : Carrier K => z.val) r.source)
      target' := Subtype.ext (congrArg (fun z : Carrier K => z.val) r.target) }
  let _ := (simplex_convex s).contractibleSpace ⟨x.val, hx⟩
  have h := (SimplyConnectedSpace.paths_homotopic (restrict p hp) (restrict q hq)).map
    (faceInclusion face)
  have hx' : faceInclusion face x' = x := Subtype.ext rfl
  have hy' : faceInclusion face y' = y := Subtype.ext rfl
  exact h.pathCast hx'.symm hy'.symm

variable [DecidableEq V]

omit [DecidableEq V] in
private lemma simplex_mono {s t : Finset V} (sub : s ⊆ t) : simplex s ⊆ simplex t :=
  fun _ hx => ⟨hx.1, hx.2.1, fun a ha => hx.2.2 a (fun h => ha (sub h))⟩

omit [Fintype V] in
private lemma pair_subset {s : Finset V} {a b : V} (ha : a ∈ s) (hb : b ∈ s) : {a,b} ⊆ s := by
  intro v hv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl <;> assumption

theorem edge_face_of_overlap {a b : V} {x : Carrier K}
    (ha : x ∈ openStar K a) (hb : x ∈ openStar K b) : {a,b} ∈ K.faces :=
  face_of_positive K x (by simp) fun v hv => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;> assumption

/-- The two radial paths through a point of an overlap give the edge
between the centers, up to homotopy fixing both endpoints. -/
theorem radial_trans_symm_homotopic_edge {a b : V} {x : Carrier K}
    (ha : x ∈ openStar K a) (hb : x ∈ openStar K b) :
    ((radialPath ha).trans (radialPath hb).symm).Homotopic
      (edgePath (edge_face_of_overlap ha hb)) := by
  obtain ⟨s, face, vanish⟩ := x.property.2.2
  have xs : x.val ∈ simplex s := ⟨x.property.1, x.property.2.1, vanish⟩
  have sub := pair_subset (mem_face_of_openStar ha xs) (mem_face_of_openStar hb xs)
  exact homotopic_in_face face _ _
    (trans_mem (s := {x : Carrier K | x.val ∈ simplex s})
      (radialPath_mem_simplex ha xs) (fun _ => radialPath_mem_simplex hb xs _))
    (fun t => simplex_mono sub (edgePath_mem_face _ t))

theorem edgePath_homotopic_refl (a : V) (face : {a,a} ∈ K.faces) :
    (edgePath face).Homotopic (Path.refl (vertex K a)) :=
  homotopic_in_face face _ _ (edgePath_mem_face face) (fun _ => vertex_mem_simplex K (by simp))

omit [Fintype V] in
private lemma edge_subface {s : Finset V} (face : s ∈ K.faces) {a b : V} (ha : a ∈ s) (hb : b ∈ s) :
    {a,b} ∈ K.faces := (K.isRelLowerSet_faces face).2 (pair_subset ha hb) (by simp)

/-- The boundary relation of a triangle holds for the geometric edge paths. -/
theorem edgePath_triangle {a b c : V} (face : {a,b,c} ∈ K.faces) :
    ((edgePath (edge_subface face (a := a) (b := b) (by simp) (by simp))).trans
      (edgePath (edge_subface face (a := b) (b := c) (by simp) (by simp)))).Homotopic
      (edgePath (edge_subface face (a := a) (b := c) (by simp) (by simp))) := by
  have ab : ({a,b} : Finset V) ⊆ {a,b,c} := pair_subset (by simp) (by simp)
  have bc : ({b,c} : Finset V) ⊆ {a,b,c} := pair_subset (by simp) (by simp)
  have ac : ({a,c} : Finset V) ⊆ {a,b,c} := pair_subset (by simp) (by simp)
  exact homotopic_in_face face _ _
    (trans_mem (s := {x : Carrier K | x.val ∈ simplex {a,b,c}})
      (fun t => simplex_mono ab (edgePath_mem_face _ t))
      (fun t => simplex_mono bc (edgePath_mem_face _ t)))
    (fun t => simplex_mono ac (edgePath_mem_face _ t))

end

end WNExternal.OpenAI.Polyhedron
