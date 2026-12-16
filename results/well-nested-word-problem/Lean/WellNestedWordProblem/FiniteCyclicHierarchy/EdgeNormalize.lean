import WellNestedWordProblem.FiniteCyclicHierarchy.EdgeBlocks

/-! The restricted edge component retains the chains of triangles that
defined it. -/

namespace WellNestedWordProblem.FiniteCyclicHierarchy.Complex

open SimpleGraph
variable {V : Type} (X : Complex V) (B : X.EdgeBlock)

private def restrictDart (a : X.graph.Dart) (inside : X.block a = B) :
    (X.edgePiece B).graph.Dart :=
  ⟨(⟨a.fst, a, inside, rfl⟩,
    ⟨a.snd, a.symm, (X.block_symm a).trans inside, rfl⟩), a.adj, inside⟩

private def forgetDart (a : (X.edgePiece B).graph.Dart) : X.graph.Dart :=
  X.dart a.adj.choose

private theorem restrictDart_of_forget (a : (X.edgePiece B).graph.Dart) :
    X.restrictDart B (X.forgetDart B a) a.adj.choose_spec = a := by
  ext <;> rfl

private theorem liftSide {a : X.graph.Dart} {inside : X.block a = B}
    {x y : X.EdgePieceVertex B} (side : a.edge = s(x.val, y.val)) :
    (X.restrictDart B a inside).edge = s(x, y) := by
  rcases Sym2.eq_iff.mp side with ⟨left, right⟩ | ⟨left, right⟩
  · exact Sym2.eq_iff.mpr (Or.inl ⟨Subtype.ext left, Subtype.ext right⟩)
  · exact Sym2.eq_iff.mpr (Or.inr ⟨Subtype.ext left, Subtype.ext right⟩)

private theorem liftStep {a b : X.graph.Dart} (step : X.EdgeStep a b)
    (inside : X.block a = B) (next : X.block b = B) :
    (X.edgePiece B).EdgeStep (X.restrictDart B a inside) (X.restrictDart B b next) := by
  rcases step with eq | ⟨x, y, z, tri, sa, sb⟩
  · exact Or.inl (X.liftSide B (x := (X.restrictDart B b next).fst)
      (y := (X.restrictDart B b next).snd) eq)
  · let xy := X.dart (X.side tri)
    let yz := X.dart (X.side (X.rotate tri))
    let zx := X.dart (X.side (X.rotate (X.rotate tri)))
    have atXY : X.block xy = B := (Quotient.sound (s := X.edgeBlockSetoid)
      (.rel a xy (Or.inr ⟨x, y, z, tri, sa, Or.inl rfl⟩))).symm.trans inside
    have atYZ : X.block yz = B := (X.block_face tri).symm.trans atXY
    have atZX : X.block zx = B := (X.block_face (X.rotate tri)).symm.trans atYZ
    let x' := (X.restrictDart B xy atXY).fst
    let y' := (X.restrictDart B yz atYZ).fst
    let z' := (X.restrictDart B zx atZX).fst
    have lift {d : X.graph.Dart} (mem : X.block d = B) (side : X.IsSide d x y z) :
        (X.edgePiece B).IsSide (X.restrictDart B d mem) x' y' z' := by
      rcases side with left | middle | right
      · exact Or.inl (X.liftSide B left)
      · exact Or.inr (Or.inl (X.liftSide B middle))
      · exact Or.inr (Or.inr (X.liftSide B right))
    exact Or.inr ⟨x', y', z', ⟨tri, atXY⟩, lift inside sa, lift next sb⟩

theorem edgePiece_single_block (a b : (X.edgePiece B).graph.Dart) :
    (X.edgePiece B).block a = (X.edgePiece B).block b := by
  have lift {d e : X.graph.Dart} (moves : Relation.EqvGen X.EdgeStep d e) :
      ∀ (inside : X.block d = B) (next : X.block e = B),
        (X.edgePiece B).block (X.restrictDart B d inside) =
          (X.edgePiece B).block (X.restrictDart B e next) := by
    induction moves with
    | rel _ _ step =>
      intro inside next
      exact Quotient.sound (s := (X.edgePiece B).edgeBlockSetoid)
        (.rel _ _ (X.liftStep B step inside next))
    | refl => intro _ _; rfl
    | symm _ _ _ ih => intro inside next; exact (ih next inside).symm
    | trans d e _ first _ ihFirst ihSecond =>
      intro inside next
      have middle : X.block e = B :=
        (Quotient.sound (s := X.edgeBlockSetoid) first).symm.trans inside
      exact (ihFirst inside middle).trans (ihSecond middle next)
  rw [← X.restrictDart_of_forget B a, ← X.restrictDart_of_forget B b]
  exact lift (Quotient.exact (s := X.edgeBlockSetoid)
    (a.adj.choose_spec.trans b.adj.choose_spec.symm)) _ _

end WellNestedWordProblem.FiniteCyclicHierarchy.Complex

#print axioms WellNestedWordProblem.FiniteCyclicHierarchy.Complex.edgePiece_single_block
