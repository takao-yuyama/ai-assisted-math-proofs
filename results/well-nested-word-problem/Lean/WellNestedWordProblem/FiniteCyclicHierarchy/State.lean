import WellNestedWordProblem.FiniteCyclicHierarchy.RipsComplex
import WellNestedWordProblem.FiniteCyclicHierarchy.SeedTree

/-! The data carried along the accessibility argument. Only triangle
orbits are required to be finite. Intermediate graphs can have infinitely
many vertex and edge orbits. -/

namespace WellNestedWordProblem.FiniteCyclicHierarchy

open WellNestedWordProblem.Classification
open MullerSchupp.CenterGeometry (Marking)
attribute [local instance] WNPlane.projectInstance

structure ActionComplex (G : Type) [Group G] where
  V : Type
  action : MulAction G V
  complex : Complex V
  connected : complex.graph.Connected
  exactness : complex.Exact
  preserves : let _ := action; complex.Preserves (G := G)
  freeEdges : let _ := action; complex.FreeEdges (G := G)
  cyclicVertices : let _ := action; ∀ v : V, IsCyclic (MulAction.stabilizer G v)
  finiteFaces : let _ := action; complex.FiniteFaceOrbits preserves

namespace ActionComplex

variable {G : Type} [Group G] (P : ActionComplex G)

abbrev Face := P.complex.OrderedFace

@[instance_reducible] def faceAction : MulAction G P.Face :=
  let _ := P.action
  P.complex.faceAction P.preserves

def Orbits : Type :=
  let _ := P.faceAction
  MulAction.orbitRel.Quotient G P.Face

instance finiteOrbits : Finite P.Orbits := P.finiteFaces

theorem face_free :
    let _ := P.faceAction
    ∀ (g : G) (f : P.Face), g • f = f → g = 1 := by
  dsimp only
  intro g f fixed
  let _ := P.action
  have atX : g • f.val.1 = f.val.1 := congrArg (fun q : P.Face => q.val.1) fixed
  have atY : g • f.val.2.1 = f.val.2.1 := congrArg (fun q : P.Face => q.val.2.1) fixed
  exact P.freeEdges g (P.complex.side f.property) atX atY

theorem noInversion (tf : ∀ g : G, IsOfFinOrder g → g = 1) :
    let _ := P.action
    ∀ (g : G) x y, P.complex.graph.Adj x y → g • x = y → g • y ≠ x := by
  dsimp only
  let _ := P.action
  intro g x y adj swap back
  have sq : g * g = 1 := P.freeEdges (g * g) adj
    ((mul_smul _ _ _).trans (swap ▸ back)) ((mul_smul _ _ _).trans (back ▸ swap))
  have fin : IsOfFinOrder g := isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by decide, pow_two g ▸ sq⟩
  exact adj.ne ((one_smul G x).symm.trans (tf g fin ▸ swap))

/-- With no triangles, exactness makes the underlying graph a tree.
All of its vertex groups already have finite hierarchies. -/
theorem hierarchy_of_no_faces [Group.FG G] (tf : ∀ g : G, IsOfFinOrder g → g = 1)
    (empty : ∀ x y z, ¬ P.complex.face x y z) : ∃ h, FiniteCyclicHierarchy G h := by
  by_contra bad
  let _ := P.action
  have tree : P.complex.graph.IsTree :=
    ⟨P.connected, P.complex.acyclic_of_exact_of_no_faces P.exactness empty⟩
  have edgeCyclic (x y : P.V) (_ : P.complex.graph.Adj x y) :
      IsCyclic (MulAction.stabilizer G x ⊓ MulAction.stabilizer G y : Subgroup G) := by
    let _ := P.cyclicVertices x
    exact Subgroup.isCyclic_of_le inf_le_left
  obtain ⟨v, _, counterexample⟩ :=
    bad_stabilizer_of_tree tree P.preserves.edge (P.noInversion tf) edgeCyclic bad
  let H := MulAction.stabilizer G v
  exact counterexample ⟨0, hierarchy_of_cyclic
    (torsionfree_preimage tf H.subtype H.subtype_injective) (P.cyclicVertices v)⟩

theorem face_inhabited_of_no_hierarchy [Group.FG G] (tf : ∀ g : G, IsOfFinOrder g → g = 1)
    (bad : ¬ ∃ h, FiniteCyclicHierarchy G h) : Nonempty P.Face := by
  by_contra empty
  exact bad (P.hierarchy_of_no_faces tf (fun x y z h => empty ⟨⟨(x, y, z), h⟩⟩))

/-- The initial action complex comes from the finite symmetric marking. -/
noncomputable def rips {T : Type} {ev : T → G} (m : Marking ev) (C : ℕ)
    (hyp : WellNestedWordProblem.Geometry.Rips.FourPoint (WellNestedWordProblem.Geometry.wordDistance m) C) : ActionComplex G where
  V := G
  action := inferInstance
  complex := ripsComplex m (2 * C + 1)
  connected := rips_connected m _ (by omega)
  exactness := rips_exact m C _ le_rfl hyp
  preserves := rips_preserves m _
  freeEdges := rips_free_edges m _
  cyclicVertices := by
    dsimp only
    intro x
    have trivial : MulAction.stabilizer G x = ⊥ := by
      ext g
      change g * x = x ↔ g = 1
      exact ⟨fun fixed => mul_right_cancel (fixed.trans (one_mul x).symm),
        fun eq => by rw [eq, one_mul]⟩
    rw [trivial]
    infer_instance
  finiteFaces := rips_finite_face_orbits m _

end ActionComplex
end WellNestedWordProblem.FiniteCyclicHierarchy

#print axioms WellNestedWordProblem.FiniteCyclicHierarchy.ActionComplex.hierarchy_of_no_faces
