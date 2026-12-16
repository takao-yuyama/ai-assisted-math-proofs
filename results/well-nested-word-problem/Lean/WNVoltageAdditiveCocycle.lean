import WNVoltageIntegralCocycle

/-! Discrete additive triangle cocycles give covering spaces. The monodromy
on an edge is translation by its cocycle value. -/

namespace WNExternal.OpenAI.Polyhedron.Voltage

open Set SimpleGraph
open scoped Topology

noncomputable section

variable {V G A : Type} {M : Type*} [Fintype V] [DecidableEq V] [Group G] [MulAction Gᵐᵒᵖ A]
variable {K : AbstractSimplicialComplex V} {v : Voltage K G}

/-- The triangle relation for coefficients in a discrete additive group. -/
structure AdditiveCocycle (v : Voltage K G) (A M : Type*) [MulAction Gᵐᵒᵖ A] [AddCommGroup M] where
  value : (V × A) → (V × A) → M
  triangle {i j k : V} (face : {i, j, k} ∈ K.faces) (s : A) :
    value (i, s) (j, rightAct (v.value i j) s) +
      value (j, rightAct (v.value i j) s) (k, rightAct (v.value i k) s) =
      value (i, s) (k, rightAct (v.value i k) s)

namespace AdditiveCocycle

variable [AddCommGroup M] (c : AdditiveCocycle v A M)

omit [Fintype V] in
theorem value_diag (x : V × A) : c.value x x = 0 := by
  have same := c.triangle (i := x.1) (j := x.1) (k := x.1)
    (by simpa using K.singleton_mem x.1) x.2
  simp only [v.self, rightAct_one, Prod.eta] at same
  exact add_right_cancel (same.trans (zero_add _).symm)

variable [TopologicalSpace A] [DiscreteTopology A] [TopologicalSpace M] [DiscreteTopology M]

def core : FiberBundleCore (V × A) (v.TotalSpace (A := A)) M where
  baseSet x := {p | p.1 ∈ openStar K x.1 ∧ v.sheetAt p x.1 = x.2}
  isOpen_baseSet x := v.isOpen_star_sheet x.1 x.2
  indexAt p := let i := (v.core (A := A)).indexAt p.1; (i, v.sheetAt p i)
  mem_baseSet_at p := ⟨(v.core (A := A)).mem_baseSet_at p.1, rfl⟩
  coordChange x y _ t := t + c.value x y
  coordChange_self x _ _ t := by rw [c.value_diag, add_zero]
  continuousOn_coordChange x y :=
    ((continuous_of_discreteTopology : Continuous (fun t : M => t + c.value x y)).comp
      continuous_snd).continuousOn
  coordChange_comp x y z p hp t := by
    have xy : rightAct (v.value x.1 y.1) x.2 = y.2 :=
      hp.1.1.2 ▸ ((v.sheetAt_chart hp.1.1.1 hp.1.2.1).symm.trans hp.1.2.2)
    have xz : rightAct (v.value x.1 z.1) x.2 = z.2 :=
      hp.1.1.2 ▸ ((v.sheetAt_chart hp.1.1.1 hp.2.1).symm.trans hp.2.2)
    have tri := c.triangle (triangle_of_positive K p.1 hp.1.1.1 hp.1.2.1 hp.2.1) x.2
    rw [xy, xz, Prod.eta, Prod.eta, Prod.eta] at tri
    rw [add_assoc, tri]

abbrev Cover := c.core.TotalSpace

theorem isCoveringMap : IsCoveringMap c.core.proj := FiberBundle.isCoveringMap

omit [Fintype V] in
private theorem triple_mem_face {cell : Finset V} (face : cell ∈ K.faces)
    {i j k : V} (hi : i ∈ cell) (hj : j ∈ cell) (hk : k ∈ cell) : {i, j, k} ∈ K.faces := by
  refine (K.isRelLowerSet_faces face).2 ?_ (by simp)
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl <;> assumption

private def corner (i : V) (s : A) (j : V) : V × A := (j, rightAct (v.value i j) s)

omit [Fintype V] [TopologicalSpace A] [DiscreteTopology A] [TopologicalSpace M] [DiscreteTopology M] in
private theorem corner_triangle {cell : Finset V} (face : cell ∈ K.faces) {root i j k : V}
    (hr : root ∈ cell) (hi : i ∈ cell) (hj : j ∈ cell) (hk : k ∈ cell) (s : A) :
    c.value (corner (v := v) root s i) (corner (v := v) root s j) +
      c.value (corner (v := v) root s j) (corner (v := v) root s k) =
      c.value (corner (v := v) root s i) (corner (v := v) root s k) := by
  have toJ : rightAct (v.value i j) (rightAct (v.value root i) s) = rightAct (v.value root j) s := by
    rw [← rightAct_mul, v.triangle _ _ _ (triple_mem_face face hr hi hj)]
  have toK : rightAct (v.value i k) (rightAct (v.value root i) s) = rightAct (v.value root k) s := by
    rw [← rightAct_mul, v.triangle _ _ _ (triple_mem_face face hr hi hk)]
  simpa only [corner, toJ, toK] using c.triangle (triple_mem_face face hi hj hk) (rightAct (v.value root i) s)

private def chartPoint (x : V × A) (p : v.TotalSpace (A := A)) (t : M) : c.Cover :=
  ⟨p, t + c.value x (c.core.indexAt p)⟩

/-- Lift a closed face from a coefficient at one vertex. -/
private def liftFace {cell : Finset V} (face : cell ∈ K.faces) {root : V} (hr : root ∈ cell)
    (s : A) (t : M) : C(simplex cell, c.Cover) where
  toFun x := c.chartPoint (root, s) (v.liftFace face hr s x) t
  continuous_toFun := by
    let e := v.liftFace face hr s
    let index (x : simplex cell) := (v.core (A := A)).indexAt (e x).1
    have inFace (x : simplex cell) : index x ∈ cell :=
      mem_face_of_openStar ((v.core (A := A)).mem_baseSet_at (e x).1) x.property
    have atIndex (x : simplex cell) : c.core.indexAt (e x) = corner (v := v) root s (index x) :=
      Prod.ext rfl (v.sheetAt_liftFace face hr (inFace x) s x)
    apply continuous_iff_continuousAt.mpr
    intro x
    let b := c.core.indexAt (e x)
    let star := e ⁻¹' c.core.baseSet b
    let chart := (c.core.localTriv b).toOpenPartialHomeomorph
    have cont : ContinuousOn (fun y => c.chartPoint b (e y) (t + c.value (root, s) b)) star :=
      chart.continuousOn_symm.comp (e.continuous.prodMk continuous_const).continuousOn
        (fun _ hy => (c.core.localTriv b).mem_target.mpr hy)
    have here : x ∈ star := c.core.mem_baseSet_at (e x)
    refine (cont.congr ?_).continuousAt (((c.core.isOpen_baseSet b).preimage e.continuous).mem_nhds here)
    intro y _
    have origin : (root, s) = corner (v := v) root s root := by simp [corner, v.self]
    have tri := c.corner_triangle face hr hr (inFace x) (inFace y) s
    rw [← origin, ← atIndex x, ← atIndex y] at tri
    change (⟨e y, t + c.value (root, s) (c.core.indexAt (e y))⟩ : c.Cover) =
      ⟨e y, (t + c.value (root, s) b) + c.value b (c.core.indexAt (e y))⟩
    rw [add_assoc, tri]

private theorem indexAt_vertex (x : V × A) : c.core.indexAt (v.vertexFiber x.1 x.2).val = x := by
  have sheet := v.sheetAt_liftFace (K.singleton_mem x.1) (Finset.mem_singleton_self x.1)
    (Finset.mem_singleton_self x.1) x.2 (faceVertex (K := K) (Finset.mem_singleton_self x.1))
  rw [v.liftFace_vertex, v.self, rightAct_one] at sheet
  let p := (v.vertexFiber x.1 x.2).val
  change ((v.core (A := A)).indexAt (vertex K x.1),
    v.sheetAt p ((v.core (A := A)).indexAt (vertex K x.1))) = x
  have index : (v.core (A := A)).indexAt (vertex K x.1) = x.1 := by
    classical
    by_contra different
    have positive := (v.core (A := A)).mem_baseSet_at (vertex K x.1)
    change 0 < (vertex K x.1).val ((v.core (A := A)).indexAt (vertex K x.1)) at positive
    have singleton := vertex_mem_simplex K (Finset.mem_singleton_self x.1)
    rw [singleton.2.2 _ (by simpa only [Finset.mem_singleton] using different)] at positive
    exact (lt_irrefl 0) positive
  rw [index, sheet]

private def vertexLift (x : V × A) (t : M) : c.core.proj ⁻¹' {(v.vertexFiber x.1 x.2).val} :=
  ⟨⟨(v.vertexFiber x.1 x.2).val, t⟩, rfl⟩

private lemma vertexLift_coefficient (x : V × A)
    (e : c.core.proj ⁻¹' {(v.vertexFiber x.1 x.2).val}) : c.vertexLift x e.val.2 = e := by
  obtain ⟨⟨p, t⟩, hp⟩ := e
  change p = (v.vertexFiber x.1 x.2).val at hp
  subst p
  rfl

private theorem monodromy_edge {x y : V × A} (e : (v.sheetGraph A).Adj x y) (t : M) :
    ∃ d : Path (v.vertexFiber x.1 x.2).val (v.vertexFiber y.1 y.2).val,
      c.isCoveringMap.monodromy (.mk d) (c.vertexLift x t) = c.vertexLift y (t + c.value x y) := by
  let face := e.1.2
  let hx : x.1 ∈ ({x.1, y.1} : Finset V) := by simp
  let hy : y.1 ∈ ({x.1, y.1} : Finset V) := by simp
  let d := simplexPath (faceVertex (K := K) hx) (faceVertex (K := K) hy)
  let f := v.liftFace face hx x.2
  have left : f (faceVertex (K := K) hx) = (v.vertexFiber x.1 x.2).val := by
    simp only [f, v.liftFace_vertex, v.self, rightAct_one]
  have right : f (faceVertex (K := K) hy) = (v.vertexFiber y.1 y.2).val := by
    change v.liftFace face hx x.2 _ = _
    rw [v.liftFace_vertex, e.2]
  let path := (d.map f.continuous).cast left.symm right.symm
  let lift := (d.map (c.liftFace face hx x.2 t).continuous).cast
    (show (c.vertexLift x t).val = c.liftFace face hx x.2 t (faceVertex (K := K) hx) from by
      change _ = c.chartPoint x (f (faceVertex (K := K) hx)) t
      rw [left, chartPoint, c.indexAt_vertex x, c.value_diag, add_zero]
      rfl)
    (show (c.vertexLift y (t + c.value x y)).val = c.liftFace face hx x.2 t (faceVertex (K := K) hy) from by
      change _ = c.chartPoint x (f (faceVertex (K := K) hy)) t
      rw [right, chartPoint, c.indexAt_vertex y]
      rfl)
  refine ⟨path, c.isCoveringMap.monodromy_eq_of_map_eq (.mk lift) ?_⟩
  apply congrArg Path.Homotopic.Quotient.mk
  apply Path.ext
  rfl

/-- A discrete additive triangle cocycle has a vertex potential on a simply
connected voltage cover. -/
theorem exists_potential [SimplyConnectedSpace (v.TotalSpace (A := A))] (base : V × A) :
    ∃ H : V × A → M, ∀ ⦃x y⦄, (v.sheetGraph A).Adj x y → c.value x y = H y - H x := by
  let p (x : V × A) : Path (v.vertexFiber base.1 base.2).val (v.vertexFiber x.1 x.2).val :=
    PathConnectedSpace.somePath _ _
  let lifted (x : V × A) := c.isCoveringMap.monodromy (.mk (p x)) (c.vertexLift base 0)
  let H (x : V × A) : M := (lifted x).val.2
  refine ⟨H, fun {x y} e => ?_⟩
  obtain ⟨d, translates⟩ := c.monodromy_edge e (H x)
  have same : Path.Homotopic.Quotient.mk (p y) =
      (Path.Homotopic.Quotient.mk (p x)).trans (.mk d) := by
    rw [← Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.eq]
    exact SimplyConnectedSpace.paths_homotopic _ _
  have liftEq : lifted y = c.vertexLift y (H x + c.value x y) := by
    change c.isCoveringMap.monodromy (.mk (p y)) (c.vertexLift base 0) = _
    rw [same, c.isCoveringMap.monodromy_trans_apply]
    change c.isCoveringMap.monodromy (.mk d) (lifted x) = _
    rw [← c.vertexLift_coefficient x (lifted x)]
    exact translates
  have coeff := congrArg (fun z : c.core.proj ⁻¹' {(v.vertexFiber y.1 y.2).val} => (z.val.2 : M)) liftEq
  change H y = H x + c.value x y at coeff
  rw [coeff]
  abel

end AdditiveCocycle

end

end WNExternal.OpenAI.Polyhedron.Voltage

#print axioms WNExternal.OpenAI.Polyhedron.Voltage.AdditiveCocycle.exists_potential
