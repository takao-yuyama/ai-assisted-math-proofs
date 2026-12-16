import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.GroupAction.Basic

/-! The two-dimensional complexes used in the hierarchy argument. Exactness
of closed edge cochains with values in `ZMod 2` detects separating edges
and passes to pieces of a resolution. -/

namespace WellNestedWordProblem.FiniteCyclicHierarchy

structure Complex (V : Type) where
  graph : SimpleGraph V
  face : V → V → V → Prop
  rotate : ∀ {x y z}, face x y z → face y z x
  swap : ∀ {x y z}, face x y z → face y x z
  side : ∀ {x y z}, face x y z → graph.Adj x y

namespace Complex

variable {V G : Type} (X : Complex V)

def flag (B : SimpleGraph V) : Complex V where
  graph := B
  face x y z := B.Adj x y ∧ B.Adj y z ∧ B.Adj z x
  rotate h := ⟨h.2.1, h.2.2, h.1⟩
  swap h := ⟨h.1.symm, h.2.2.symm, h.2.1.symm⟩
  side h := h.1

/-- Ordered vertices give consistent sides when changing face markings. -/
def OrderedFace := {v : V × V × V // X.face v.1 v.2.1 v.2.2}

structure Preserves [Group G] [MulAction G V] : Prop where
  edge : ∀ (g : G) {x y}, X.graph.Adj x y → X.graph.Adj (g • x) (g • y)
  face : ∀ (g : G) {x y z}, X.face x y z → X.face (g • x) (g • y) (g • z)

@[instance_reducible] def faceAction [Group G] [MulAction G V] (h : X.Preserves (G := G)) :
    MulAction G X.OrderedFace where
  smul g p := ⟨(g • p.val.1, g • p.val.2.1, g • p.val.2.2), h.face g p.property⟩
  one_smul p := by
    apply Subtype.ext
    exact Prod.ext (one_smul G _) (Prod.ext (one_smul G _) (one_smul G _))
  mul_smul g h p := by
    apply Subtype.ext
    exact Prod.ext (mul_smul g h _) (Prod.ext (mul_smul g h _) (mul_smul g h _))

def FreeEdges [Group G] [MulAction G V] : Prop :=
  ∀ (g : G) ⦃x y⦄, X.graph.Adj x y → g • x = x → g • y = y → g = 1

def FiniteFaceOrbits [Group G] [MulAction G V] (action : X.Preserves (G := G)) : Prop :=
  let _ := X.faceAction action
  Finite (MulAction.orbitRel.Quotient G X.OrderedFace)

structure Cochain (V : Type) where
  value : V → V → ZMod 2
  symm : ∀ x y, value x y = value y x
  diag : ∀ x, value x x = 0

theorem add_self_modTwo (a : ZMod 2) : a + a = 0 := by
  rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]

theorem add_eq_iff_eq_add {a b c : ZMod 2} : a + b = c ↔ a = b + c := by
  constructor <;> intro h
  · rw [← h, add_comm a b, ← add_assoc, add_self_modTwo, zero_add]
  · rw [h, add_comm b c, add_assoc, add_self_modTwo, add_zero]

def Closed (w : Cochain V) : Prop :=
  ∀ ⦃x y z⦄, X.face x y z → w.value x y + w.value y z = w.value x z

def Exact : Prop :=
  ∀ w : Cochain V, X.Closed w →
    ∃ f : V → ZMod 2, ∀ ⦃x y⦄, X.graph.Adj x y → f x + f y = w.value x y

/-- A cut for each edge of a graph suffices for acyclicity. -/
theorem acyclic_of_cuts {B : SimpleGraph V}
    (cuts : ∀ x y, B.Adj x y → ∃ f : V → ZMod 2, f x ≠ f y ∧
      ∀ ⦃u v⦄, B.Adj u v → s(u, v) ≠ s(x, y) → f u = f v) :
    B.IsAcyclic := by
  apply SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mpr
  intro x y xy
  obtain ⟨f, different, constant⟩ := cuts x y xy
  apply SimpleGraph.isBridge_iff_forall_walk_mem_edges.mpr
  intro p
  by_contra missing
  apply different
  have same {a b : V} (q : B.Walk a b) (absent : s(x, y) ∉ q.edges) : f a = f b := by
    induction q with
    | nil => rfl
    | cons e tail ih =>
      rw [SimpleGraph.Walk.edges_cons, List.mem_cons, not_or] at absent
      exact (constant e (Ne.symm absent.1)).trans (ih absent.2)
  exact same p missing

/-- With no triangles, the indicator of any edge is a closed cochain. -/
theorem acyclic_of_exact_of_no_faces (exactness : X.Exact)
    (empty : ∀ x y z, ¬ X.face x y z) : X.graph.IsAcyclic := by
  classical
  apply acyclic_of_cuts
  intro x y xy
  let w : Cochain V :=
    { value := fun u v => if s(u, v) = s(x, y) then 1 else 0
      symm := fun u v => by rw [Sym2.eq_swap]
      diag := fun u => by
        have ne : s(u, u) ≠ s(x, y) := fun eq =>
          xy.ne (Sym2.mk_isDiag_iff.mp ((congrArg Sym2.IsDiag eq).mp (by simp)))
        simp [ne] }
  obtain ⟨f, values⟩ := exactness w (fun {_ _ _} h => (empty _ _ _ h).elim)
  have different : f x ≠ f y := by
    intro same
    have step := values xy
    rw [same, add_self_modTwo] at step
    simp [w] at step
  refine ⟨f, different, fun {u v} e other => ?_⟩
  have step : f u + f v = 0 := by simpa [w, other] using values e
  simpa only [add_zero] using (add_eq_iff_eq_add.mp step)

end Complex
end WellNestedWordProblem.FiniteCyclicHierarchy
