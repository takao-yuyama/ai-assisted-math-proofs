import WellNestedWordProblem.FiniteCyclicHierarchy.Complex

/-! Decompose a complex at vertices by putting edges that belong to the
same triangle in one component. Each resulting piece has the exactness
property of the original complex. -/

namespace WellNestedWordProblem.FiniteCyclicHierarchy.Complex

open SimpleGraph
variable {V : Type} (X : Complex V)

def dart {x y : V} (h : X.graph.Adj x y) : X.graph.Dart := ⟨(x, y), h⟩

def IsSide (e : X.graph.Dart) (x y z : V) : Prop :=
  e.edge = s(x, y) ∨ e.edge = s(y, z) ∨ e.edge = s(z, x)

def EdgeStep (a b : X.graph.Dart) : Prop :=
  a.edge = b.edge ∨ ∃ x y z, X.face x y z ∧ X.IsSide a x y z ∧ X.IsSide b x y z

def edgeBlockSetoid : Setoid X.graph.Dart := Relation.EqvGen.setoid X.EdgeStep

abbrev EdgeBlock := Quotient X.edgeBlockSetoid

def block (e : X.graph.Dart) : X.EdgeBlock := Quotient.mk _ e

theorem block_symm (e : X.graph.Dart) : X.block e.symm = X.block e :=
  Quotient.sound (.rel _ _ (Or.inl e.edge_symm))

theorem block_face {x y z : V} (face : X.face x y z) :
    X.block (X.dart (X.side face)) = X.block (X.dart (X.side (X.rotate face))) :=
  Quotient.sound (.rel _ _ (Or.inr ⟨x, y, z, face, Or.inl rfl, Or.inr (Or.inl rfl)⟩))

theorem block_face_across {x y z : V} (face : X.face x y z) :
    X.block (X.dart (X.side face)) = X.block (X.dart (X.side (X.rotate (X.rotate face))).symm) := by
  have first := X.block_face face
  have second := X.block_face (X.rotate face)
  exact (first.trans second).trans (X.block_symm (X.dart (X.side (X.rotate (X.rotate face))))).symm

def Incident (B : X.EdgeBlock) (x : V) : Prop :=
  ∃ e : X.graph.Dart, X.block e = B ∧ e.fst = x

private def InBlock (B : X.EdgeBlock) (x y : V) : Prop :=
  ∃ h : X.graph.Adj x y, X.block (X.dart h) = B

private theorem InBlock.symm {X : Complex V} {B : X.EdgeBlock} {x y : V} :
    X.InBlock B x y → X.InBlock B y x := by
  rintro ⟨h, same⟩
  exact ⟨h.symm, (X.block_symm (X.dart h)).trans same⟩

private theorem InBlock.source {X : Complex V} {B : X.EdgeBlock} {x y : V}
    (h : X.InBlock B x y) : X.Incident B x := by
  obtain ⟨e, same⟩ := h
  exact ⟨X.dart e, same, rfl⟩

private theorem InBlock.target {X : Complex V} {B : X.EdgeBlock} {x y : V}
    (h : X.InBlock B x y) : X.Incident B y :=
  h.symm.source

abbrev EdgePieceVertex (B : X.EdgeBlock) := {x // X.Incident B x}

def edgePiece (B : X.EdgeBlock) : Complex (X.EdgePieceVertex B) where
  graph :=
    { Adj := fun x y => X.InBlock B x.val y.val
      symm := ⟨fun {_ _} h => h.symm⟩
      loopless := ⟨fun _ h => h.choose.ne rfl⟩ }
  face x y z := ∃ h : X.face x.val y.val z.val, X.block (X.dart (X.side h)) = B
  rotate := by
    rintro x y z ⟨h, same⟩
    exact ⟨X.rotate h, (X.block_face h).symm.trans same⟩
  swap := by
    rintro x y z ⟨h, same⟩
    exact ⟨X.swap h, (X.block_symm (X.dart (X.side h))).trans same⟩
  side face := ⟨X.side face.choose, face.choose_spec⟩

private noncomputable def extendEdgePiece {B : X.EdgeBlock}
    (w : Cochain (X.EdgePieceVertex B)) : Cochain V := by
  classical
  let value (x y : V) := if h : X.InBlock B x y then w.value ⟨x, h.source⟩ ⟨y, h.target⟩ else 0
  refine ⟨value, ?_, ?_⟩
  · intro x y
    by_cases h : X.InBlock B x y
    · simpa [value, h, h.symm] using w.symm ⟨x, h.source⟩ ⟨y, h.target⟩
    · have hn : ¬ X.InBlock B y x := fun h' => h h'.symm
      simp [value, h, hn]
  · intro x
    have hn : ¬ X.InBlock B x x := fun h => h.choose.ne rfl
    simp [value, hn]

/-- An edge component contains all three sides of each of its triangles.
A closed cochain on a piece thus extends by zero to a closed cochain
on the original complex. -/
theorem edgePiece_exact (exactness : X.Exact) (B : X.EdgeBlock) : (X.edgePiece B).Exact := by
  classical
  intro w closed
  let v := X.extendEdgePiece w
  have closed_v : X.Closed v := by
    intro x y z h
    have xy : X.InBlock B x y ↔ X.block (X.dart (X.side h)) = B :=
      ⟨fun ⟨_, same⟩ => same, fun same => ⟨X.side h, same⟩⟩
    have yz : X.InBlock B y z ↔ X.block (X.dart (X.side h)) = B :=
      ⟨fun ⟨_, same⟩ => (X.block_face h).trans same,
        fun same => ⟨X.side (X.rotate h), (X.block_face h).symm.trans same⟩⟩
    have xz : X.InBlock B x z ↔ X.block (X.dart (X.side h)) = B :=
      ⟨fun ⟨_, same⟩ => (X.block_face_across h).trans same,
        fun same => ⟨(X.side (X.rotate (X.rotate h))).symm, (X.block_face_across h).symm.trans same⟩⟩
    by_cases same : X.block (X.dart (X.side h)) = B
    · have hxy := xy.mpr same
      have hyz := yz.mpr same
      have hxz := xz.mpr same
      have lift : (X.edgePiece B).face ⟨x, hxy.source⟩ ⟨y, hyz.source⟩ ⟨z, hxz.target⟩ := ⟨h, same⟩
      simpa [v, extendEdgePiece, hxy, hyz, hxz] using closed lift
    · simp [v, extendEdgePiece, xy.not.mpr same, yz.not.mpr same, xz.not.mpr same]
  obtain ⟨f, hf⟩ := exactness v closed_v
  refine ⟨fun x => f x.val, fun {x y} e => ?_⟩
  have h : X.InBlock B x.val y.val := e
  simpa [v, extendEdgePiece, h] using hf h.choose

end WellNestedWordProblem.FiniteCyclicHierarchy.Complex

#print axioms WellNestedWordProblem.FiniteCyclicHierarchy.Complex.edgePiece_exact
