import WellNestedWordProblem.FiniteCyclicHierarchy.BlockDescent
import WellNestedWordProblem.FiniteCyclicHierarchy.BlockTransfer
import WellNestedWordProblem.FiniteCyclicHierarchy.EdgeNormalize
import WellNestedWordProblem.FiniteCyclicHierarchy.ConeNormalize

/-! After the two block decompositions every side is in a single edge
component and every face is in a single cone component. -/

namespace WellNestedWordProblem.FiniteCyclicHierarchy.Complex

open SimpleGraph
variable {V : Type} (X : Complex V)

private def faceBlock (f : X.OrderedFace) : X.EdgeBlock :=
  X.block (X.dart (X.side f.property))

private theorem faceBlock_eq_of_cone_eq {p q : X.OrderedFace} (same : X.cone p = X.cone q) :
    X.faceBlock p = X.faceBlock q := by
  have step : Relation.EqvGen X.ConeStep p q := Quotient.exact (s := X.coneSetoid) same
  clear same
  induction step with
  | rel _ _ h =>
    cases h with
    | rotate =>
      rename_i f
      exact X.block_face f.property
    | swap =>
      rename_i f
      exact (X.block_symm (X.dart (X.side f.property))).symm
    | fan => rfl
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ first second => exact first.trans second

private theorem block_eq_of_side (f : X.OrderedFace) (e : X.graph.Dart)
    (on : X.OnFace ⟨e.edge, e.edge_mem⟩ f) : X.block e = X.faceBlock f :=
  Quotient.sound (s := X.edgeBlockSetoid)
    (.rel _ _ (Or.inr ⟨_, _, _, f.property, on, Or.inl rfl⟩))

theorem conePiece_single_edge_block (C : X.ConeBlock) (a b : (X.conePiece C).graph.Dart) :
    (X.conePiece C).block a = (X.conePiece C).block b := by
  let Y := X.conePiece C
  have supported (d : Y.graph.Dart) : ∃ t : Y.OrderedFace, Y.OnFace ⟨d.edge, d.edge_mem⟩ t := by
    obtain ⟨adj, t, atC, on⟩ := d.adj
    let x : X.ConeVertex C := ⟨t.val.1, _, X.side t.property, t, atC, Or.inl rfl⟩
    let y : X.ConeVertex C := ⟨t.val.2.1, _, X.side (X.rotate t.property), t, atC, Or.inr (Or.inl rfl)⟩
    let z : X.ConeVertex C := ⟨t.val.2.2, _,
      X.side (X.rotate (X.rotate t.property)), t, atC, Or.inr (Or.inr rfl)⟩
    have check {p q : X.ConeVertex C} (eq : s(d.fst.val, d.snd.val) = s(p.val, q.val)) :
        d.edge = s(p, q) := by
      rcases Sym2.eq_iff.mp eq with ⟨first, second⟩ | ⟨first, second⟩
      · exact Sym2.eq_iff.mpr (Or.inl ⟨Subtype.ext first, Subtype.ext second⟩)
      · exact Sym2.eq_iff.mpr (Or.inr ⟨Subtype.ext first, Subtype.ext second⟩)
    refine ⟨Y.ordered (show Y.face x y z from ⟨t.property, atC⟩), ?_⟩
    rcases on with first | second | third
    · exact Or.inl (check first)
    · exact Or.inr (Or.inl (check second))
    · exact Or.inr (Or.inr (check third))
  obtain ⟨f, hf⟩ := supported a
  obtain ⟨g, hg⟩ := supported b
  exact (Y.block_eq_of_side f a hf).trans
    ((Y.faceBlock_eq_of_cone_eq (X.conePiece_single_cone C f g)).trans (Y.block_eq_of_side g b hg).symm)

end WellNestedWordProblem.FiniteCyclicHierarchy.Complex

namespace WellNestedWordProblem.FiniteCyclicHierarchy

structure Normalized {G : Type} [Group G] (P : ActionComplex G) : Prop where
  edges : ∀ a b : P.complex.graph.Dart, P.complex.block a = P.complex.block b
  cones : ∀ f g : P.Face, P.complex.cone f = P.complex.cone g

theorem Normalized.of_conePiece {G : Type} [Group G] (P : ActionComplex G)
    (C : P.complex.ConeBlock) : Normalized (P.coneChild C) :=
  ⟨P.complex.conePiece_single_edge_block C, P.complex.conePiece_single_cone C⟩

end WellNestedWordProblem.FiniteCyclicHierarchy
