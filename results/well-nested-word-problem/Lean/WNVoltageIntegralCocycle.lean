import WellNestedWordProblem.AnnulusSplitting.CoverGraph
import WNGraphVertexLinkCut
import WNPolyhedronCoverCoordinates
import Mathlib.Topology.Covering.AddCircle

/-! An integral triangle cocycle on a voltage cover induces a continuous
map to the circle. The edge integrals are the increments of real lifts of
this map, so they vanish on loops when the voltage cover is simply connected. -/

namespace WNExternal.OpenAI.Polyhedron.Voltage

open Set SimpleGraph WellNestedWordProblem.GraphEnds
open scoped Topology BigOperators

variable {V G A : Type} [DecidableEq V] [Group G] [MulAction Gᵐᵒᵖ A]
variable {K : AbstractSimplicialComplex V}

/-- The graph of lifted vertices and edges for an arbitrary sheet action. -/
def sheetGraph (v : Voltage K G) (A : Type) [MulAction Gᵐᵒᵖ A] : SimpleGraph (V × A) where
  Adj x y := (WellNestedWordProblem.AnnulusSplitting.baseGraph K).Adj x.1 y.1 ∧
    rightAct (v.value x.1 y.1) x.2 = y.2
  symm := ⟨fun x y ⟨edge, sheet⟩ => ⟨edge.symm, by
    rw [← sheet, v.reverse edge.2, ← rightAct_mul, mul_inv_cancel, rightAct_one]⟩⟩
  loopless := ⟨fun _ edge => edge.1.ne rfl⟩

/-- Integer values with zero sum around every lifted triangle. Allowing
repeated corners imposes the diagonal and reversal identities on edges. -/
structure IntegralCocycle (v : Voltage K G) (A : Type) [MulAction Gᵐᵒᵖ A] where
  value : (V × A) → (V × A) → ℤ
  triangle {i j k : V} (face : {i,j,k} ∈ K.faces) (s : A) :
    value (i,s) (j,rightAct (v.value i j) s) +
      value (j,rightAct (v.value i j) s) (k,rightAct (v.value i k) s) =
      value (i,s) (k,rightAct (v.value i k) s)

namespace IntegralCocycle

variable {v : Voltage K G} (c : IntegralCocycle v A)

theorem value_diag (i : V) (s : A) : c.value (i,s) (i,s) = 0 := by
  have h := c.triangle (i := i) (j := i) (k := i) (by simpa using K.singleton_mem i) s
  simp only [v.self, rightAct_one] at h
  omega

section Circle

variable [Fintype V] [TopologicalSpace A] [DiscreteTopology A]

noncomputable section

private def localHeight (u : V × A) : v.TotalSpace (A := A) → ℝ :=
  v.affineExtension (fun w => (c.value u w : ℝ))

private theorem localHeight_change_corner {cell : Finset V} (face : cell ∈ K.faces)
    {i j : V} (hi : i ∈ cell) (hj : j ∈ cell) (s : A) (x : simplex cell) :
    c.localHeight (i,s) (v.liftFace face hi s x) =
      (c.value (i,s) (j,rightAct (v.value i j) s) : ℝ) +
        c.localHeight (j,rightAct (v.value i j) s) (v.liftFace face hi s x) := by
  have total : ∑ k ∈ cell, x.val k = 1 :=
    (Finset.sum_subset (Finset.subset_univ cell) (fun k _ hk => x.property.2.2 k hk)).trans
      x.property.2.1
  simp only [localHeight, v.affineExtension_liftFace]
  calc
    _ = ∑ k ∈ cell, x.val k * ((c.value (i,s) (j,rightAct (v.value i j) s) : ℝ) +
        (c.value (j,rightAct (v.value i j) s) (k,rightAct (v.value i k) s) : ℝ)) := by
      apply Finset.sum_congr rfl
      intro k hk
      have subface : {i,j,k} ∈ K.faces := by
        apply (K.isRelLowerSet_faces face).2 _ (by simp)
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> assumption
      rw [← Int.cast_add, c.triangle subface s]
    _ = _ := by simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, total, one_mul]

private theorem circle_int (n : ℤ) : ((n : ℝ) : AddCircle (1 : ℝ)) = 0 := by
  exact (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨n, by simp⟩

/-- Reduce the affine primitive in any active vertex chart modulo integers. -/
def circleHeight (p : v.TotalSpace (A := A)) : AddCircle (1 : ℝ) :=
  let i := (exists_positive K p.1).choose
  (c.localHeight (i, v.sheetAt p i) p : AddCircle (1 : ℝ))

private theorem circleHeight_liftFace {cell : Finset V} (face : cell ∈ K.faces)
    {i : V} (hi : i ∈ cell) (s : A) (x : simplex cell) :
    c.circleHeight (v.liftFace face hi s x) =
      (c.localHeight (i,s) (v.liftFace face hi s x) : AddCircle (1 : ℝ)) := by
  let p := v.liftFace face hi s x
  let j := (exists_positive K p.1).choose
  have hpos : p.1 ∈ openStar K j := (exists_positive K p.1).choose_spec
  have hj : j ∈ cell := mem_face_of_openStar hpos x.property
  have sheet := v.sheetAt_liftFace face hi hj s x
  change (c.localHeight (j, v.sheetAt p j) p : AddCircle (1 : ℝ)) =
    (c.localHeight (i,s) p : AddCircle (1 : ℝ))
  rw [show v.sheetAt p j = rightAct (v.value i j) s from sheet,
    c.localHeight_change_corner face hi hj, AddCircle.coe_add, circle_int, zero_add]

theorem circleHeight_of_star {p : v.TotalSpace (A := A)} {i : V} (hi : p.1 ∈ openStar K i) :
    c.circleHeight p = (c.localHeight (i, v.sheetAt p i) p : AddCircle (1 : ℝ)) := by
  obtain ⟨cell, face, vanish⟩ := p.1.property.2.2
  have hx : p.1.val ∈ simplex cell := ⟨p.1.property.1, p.1.property.2.1, vanish⟩
  have eq := c.circleHeight_liftFace face (mem_face_of_openStar hi hx) (v.sheetAt p i) ⟨p.1.val,hx⟩
  rwa [v.liftFace_at_point face hx hi] at eq

theorem continuous_circleHeight : Continuous c.circleHeight := by
  apply continuous_iff_continuousAt.mpr
  intro p
  obtain ⟨i, hi⟩ := exists_positive K p.1
  let s := v.sheetAt p i
  have cont : Continuous (fun q : v.TotalSpace (A := A) =>
      (c.localHeight (i,s) q : AddCircle (1 : ℝ))) :=
    (AddCircle.continuous_mk' (1 : ℝ)).comp (v.continuous_affineExtension _)
  have star := v.isOpen_star_sheet i s
  refine (cont.continuousOn.congr ?_).continuousAt (star.mem_nhds ⟨hi,rfl⟩)
  rintro q ⟨pos, sheet⟩
  rw [c.circleHeight_of_star pos, sheet]

theorem circleHeight_vertex (x : V × A) : c.circleHeight (v.vertexFiber x.1 x.2).val = 0 := by
  let hi : x.1 ∈ ({x.1} : Finset V) := Finset.mem_singleton_self _
  have eq := c.circleHeight_liftFace (K.singleton_mem x.1) hi x.2 (faceVertex (K := K) hi)
  rw [v.liftFace_vertex, v.self, rightAct_one] at eq
  rw [eq, localHeight, v.affineExtension_vertex, c.value_diag, Int.cast_zero, AddCircle.coe_zero]

private def edgePath {u w : V × A} (e : (v.sheetGraph A).Adj u w) :
    Path (v.vertexFiber u.1 u.2).val (v.vertexFiber w.1 w.2).val :=
  let hi : u.1 ∈ ({u.1,w.1} : Finset V) := by simp
  let hj : w.1 ∈ ({u.1,w.1} : Finset V) := by simp
  (((simplexPath (faceVertex (K := K) hi) (faceVertex (K := K) hj)).map
      (v.liftFace e.1.2 hi u.2).continuous).cast
    (by rw [v.liftFace_vertex, v.self, rightAct_one])
    (by rw [v.liftFace_vertex, e.2]))

private theorem circleHeight_edgePath {u w : V × A} (e : (v.sheetGraph A).Adj u w)
    (t : unitInterval) :
    c.circleHeight (edgePath e t) = (((t : ℝ) * (c.value u w : ℝ)) : AddCircle (1 : ℝ)) := by
  let hi : u.1 ∈ ({u.1,w.1} : Finset V) := by simp
  let hj : w.1 ∈ ({u.1,w.1} : Finset V) := by simp
  change c.circleHeight (v.liftFace e.1.2 hi u.2 (simplexPath (faceVertex (K := K) hi)
    (faceVertex (K := K) hj) t)) = _
  rw [c.circleHeight_liftFace, localHeight, v.affineExtension_liftFace_path,
    v.liftFace_vertex, v.liftFace_vertex, v.self, rightAct_one, e.2,
    v.affineExtension_vertex, v.affineExtension_vertex]
  cases u
  cases w
  simp [c.value_diag]

private def realEdgePath (r z : ℤ) : Path (r : ℝ) ((r + z : ℤ) : ℝ) where
  toFun t := (r : ℝ) + (t : ℝ) * (z : ℝ)
  continuous_toFun := continuous_const.add (continuous_subtype_val.mul continuous_const)
  source' := by simp
  target' := by simp

private theorem exists_walk_lift {u w : V × A} (p : (v.sheetGraph A).Walk u w) (r : ℤ) :
    ∃ γ : Path (v.vertexFiber u.1 u.2).val (v.vertexFiber w.1 w.2).val,
      ∃ Γ : Path (r : ℝ) ((r + walkIntegral c.value p : ℤ) : ℝ),
        ∀ t, (Γ t : AddCircle (1 : ℝ)) = c.circleHeight (γ t) := by
  induction p generalizing r with
  | nil =>
    refine ⟨Path.refl _, (Path.refl (r : ℝ)).cast rfl (by simp), fun _ => ?_⟩
    change ((r : ℝ) : AddCircle (1 : ℝ)) = c.circleHeight (v.vertexFiber _ _).val
    rw [c.circleHeight_vertex, circle_int]
  | @cons u w z e p ih =>
    obtain ⟨γ, Γ, agrees⟩ := ih (r + c.value u w)
    refine ⟨(edgePath e).trans γ, ((realEdgePath r (c.value u w)).trans Γ).cast rfl (by
      rw [walkIntegral_cons, add_assoc]), fun t => ?_⟩
    simp only [Path.cast_coe, Path.trans_apply]
    split_ifs
    · rw [c.circleHeight_edgePath]
      change (((r : ℝ) + _ : ℝ) : AddCircle (1 : ℝ)) = _
      rw [AddCircle.coe_add, circle_int, zero_add]
    · exact agrees _

/-- A cocycle on the simply connected total space has zero periods on
all closed walks in its lifted graph. -/
theorem walkIntegral_loop [SimplyConnectedSpace (v.TotalSpace (A := A))]
    {u : V × A} (p : (v.sheetGraph A).Walk u u) : walkIntegral c.value p = 0 := by
  obtain ⟨γ, Γ, agrees⟩ := c.exists_walk_lift p 0
  let f : C(v.TotalSpace (A := A), AddCircle (1 : ℝ)) := ⟨c.circleHeight,c.continuous_circleHeight⟩
  let p₀ := γ.map f.continuous
  let p₁ := (Path.refl (v.vertexFiber u.1 u.2).val).map f.continuous
  let cov := AddCircle.isCoveringMap_coe (1 : ℝ)
  have base₀ : p₀.toContinuousMap 0 = ((0 : ℝ) : AddCircle (1 : ℝ)) := by
    rw [show p₀.toContinuousMap 0 = f (v.vertexFiber u.1 u.2).val from p₀.source]
    exact c.circleHeight_vertex u
  have base₁ : p₁.toContinuousMap 0 = ((0 : ℝ) : AddCircle (1 : ℝ)) := by
    rw [show p₁.toContinuousMap 0 = f (v.vertexFiber u.1 u.2).val from p₁.source]
    exact c.circleHeight_vertex u
  have null : p₀.Homotopic p₁ :=
    (SimplyConnectedSpace.paths_homotopic γ (Path.refl _)).map f
  have lift₀ : (Γ : unitInterval → ℝ) = cov.liftPath p₀.toContinuousMap 0 base₀ :=
    (cov.eq_liftPath_iff base₀).mpr ⟨Γ.continuous, funext agrees, by simp⟩
  have lift₁ : (fun _ : unitInterval => (0 : ℝ)) = cov.liftPath p₁.toContinuousMap 0 base₁ :=
    (cov.eq_liftPath_iff base₁).mpr
      ⟨continuous_const, funext (fun _ => base₁.symm), rfl⟩
  have finish := cov.liftPath_apply_one_eq_of_homotopicRel null 0 base₀ base₁
  rw [← lift₀, ← lift₁, Γ.target, zero_add] at finish
  change (walkIntegral c.value p : ℝ) = 0 at finish
  exact_mod_cast finish

end

end Circle

end IntegralCocycle

end WNExternal.OpenAI.Polyhedron.Voltage

#print axioms WNExternal.OpenAI.Polyhedron.Voltage.IntegralCocycle.continuous_circleHeight
#print axioms WNExternal.OpenAI.Polyhedron.Voltage.IntegralCocycle.walkIntegral_loop
