import WellNestedWordProblem.FiniteCyclicHierarchy.ConePieces

/-! Connectivity of the pieces of both block decompositions. -/

namespace WellNestedWordProblem.FiniteCyclicHierarchy.Complex

open SimpleGraph
variable {V : Type} (X : Complex V)

theorem edgePiece_connected (B : X.EdgeBlock) : (X.edgePiece B).graph.Connected := by
  let lift (e : X.graph.Dart) (h : X.block e = B) : X.EdgePieceVertex B := ⟨e.fst, e, h, rfl⟩
  have lifted (e : X.graph.Dart) (h : X.block e = B) :
      (X.edgePiece B).graph.Adj (lift e h) (lift e.symm ((X.block_symm e).trans h)) := ⟨e.adj, h⟩
  have meets_face {x y z : V} (f : X.face x y z) (e : X.graph.Dart)
      (he : X.IsSide e x y z) (belongs : X.block e = B) :
      ∃ hx : X.Incident B x, (X.edgePiece B).graph.Reachable (lift e belongs) ⟨x, hx⟩ := by
    let a := X.dart (X.side f)
    let b := X.dart (X.side (X.rotate f))
    let c := X.dart (X.side (X.rotate (X.rotate f)))
    have atA : X.block a = B := (Quotient.sound (s := X.edgeBlockSetoid)
      (Relation.EqvGen.rel _ _ (Or.inr ⟨x, y, z, f, Or.inl rfl, he⟩))).trans belongs
    have atB : X.block b = B := (X.block_face f).symm.trans atA
    have atC : X.block c = B := (X.block_face (X.rotate f)).symm.trans atB
    have xAt : X.Incident B x := ⟨a, atA, rfl⟩
    have yAt : X.Incident B y := ⟨b, atB, rfl⟩
    have zAt : X.Incident B z := ⟨c, atC, rfl⟩
    have route {v : V} (site : X.Incident B v) (inside : v = x ∨ v = y ∨ v = z) :
        (X.edgePiece B).graph.Reachable ⟨v, site⟩ ⟨x, xAt⟩ := by
      rcases inside with rfl | rfl | rfl
      · exact Reachable.rfl
      · exact (lifted a atA).symm.reachable
      · exact (lifted c atC).reachable
    have source : e.fst = x ∨ e.fst = y ∨ e.fst = z := by
      rcases he with first | second | third
      · exact (Sym2.eq_iff.mp first).elim (fun h => Or.inl h.1) (fun h => Or.inr (Or.inl h.1))
      · exact (Sym2.eq_iff.mp second).elim (fun h => Or.inr (Or.inl h.1)) (fun h => Or.inr (Or.inr h.1))
      · exact (Sym2.eq_iff.mp third).elim (fun h => Or.inr (Or.inr h.1)) (fun h => Or.inl h.1)
    exact ⟨xAt, route (lift e belongs).property source⟩
  have along (e d : X.graph.Dart) (eq : Relation.EqvGen X.EdgeStep e d)
      (eB : X.block e = B) (dB : X.block d = B) :
      (X.edgePiece B).graph.Reachable (lift e eB) (lift d dB) := by
    induction eq with
    | rel e d step =>
      rcases step with same | ⟨x, y, z, face, first, second⟩
      · rcases (dart_edge_eq_iff e d).mp same with rfl | rfl
        · exact Reachable.rfl
        · exact (lifted d dB).symm.reachable
      · obtain ⟨_, firstPath⟩ := meets_face face e first eB
        obtain ⟨_, secondPath⟩ := meets_face face d second dB
        exact firstPath.trans secondPath.symm
    | refl => exact Reachable.rfl
    | symm _ _ _ ih => exact (ih dB eB).symm
    | trans e f d firstStep _ first second =>
      have eq : X.block e = X.block f := Quotient.sound firstStep
      have mid := eq.symm.trans eB
      exact (first eB mid).trans (second mid dB)
  let _ : Nonempty (X.EdgePieceVertex B) := ⟨lift B.out (Quotient.out_eq B)⟩
  refine ⟨fun x y => ?_⟩
  obtain ⟨x, e, eB, rfl⟩ := x
  obtain ⟨y, d, dB, rfl⟩ := y
  exact along e d (Quotient.exact (eB.trans dB.symm)) eB dB

theorem conePiece_connected (C : X.ConeBlock) : (X.conePiece C).graph.Connected := by
  let fromFace (t : X.OrderedFace) (ht : X.cone t = C) : X.ConeVertex C :=
    ⟨t.val.1, t.val.2.1, X.side t.property, t, ht, Or.inl rfl⟩
  have facePaths (t : X.OrderedFace) (ht : X.cone t = C) :
      ∀ v : X.ConeVertex C, (v.val = t.val.1 ∨ v.val = t.val.2.1 ∨ v.val = t.val.2.2) →
        (X.conePiece C).graph.Reachable v (fromFace t ht) := by
    have first : X.InCone C t.val.1 t.val.2.1 := ⟨X.side t.property, t, ht, Or.inl rfl⟩
    have last : X.InCone C t.val.2.2 t.val.1 :=
      ⟨X.side (X.rotate (X.rotate t.property)), t, ht, Or.inr (Or.inr rfl)⟩
    rintro ⟨v, inc⟩ (rfl | rfl | rfl)
    · exact Reachable.rfl
    · exact (show (X.conePiece C).graph.Adj ⟨_, inc⟩ (fromFace t ht) from first.symm).reachable
    · exact (show (X.conePiece C).graph.Adj ⟨_, inc⟩ (fromFace t ht) from last).reachable
  have every (v : X.ConeVertex C) : ∃ (t : X.OrderedFace) (block : X.cone t = C),
      (X.conePiece C).graph.Reachable v (fromFace t block) := by
    obtain ⟨v, w, edge, t, block, side⟩ := v
    have present : v = t.val.1 ∨ v = t.val.2.1 ∨ v = t.val.2.2 := by
      rcases side with first | next | last
      · exact (Sym2.eq_iff.mp first).elim (fun h => Or.inl h.1) (fun h => Or.inr (Or.inl h.1))
      · exact (Sym2.eq_iff.mp next).elim (fun h => Or.inr (Or.inl h.1)) (fun h => Or.inr (Or.inr h.1))
      · exact (Sym2.eq_iff.mp last).elim (fun h => Or.inr (Or.inr h.1)) (fun h => Or.inl h.1)
    exact ⟨t, block, facePaths t block _ present⟩
  have vertex (t t' : X.OrderedFace) (eq : Relation.EqvGen X.ConeStep t t')
      (h : X.cone t = C) (h' : X.cone t' = C) :
      (X.conePiece C).graph.Reachable (fromFace t h) (fromFace t' h') := by
    induction eq with
    | rel t t' step =>
      cases step with
      | rotate t => exact (facePaths t h _ (Or.inr (Or.inl rfl))).symm
      | swap t => exact (facePaths t h _ (Or.inr (Or.inl rfl))).symm
      | fan _ _ _ => exact Reachable.rfl
    | refl => exact Reachable.rfl
    | symm _ _ _ ih => exact (ih h' h).symm
    | trans a b c firstStep _ first second =>
      have eq : X.cone a = X.cone b := Quotient.sound firstStep
      have mid := eq.symm.trans h
      exact (first h mid).trans (second mid h')
  let _ : Nonempty (X.ConeVertex C) := ⟨fromFace C.out (Quotient.out_eq C)⟩
  refine ⟨fun x y => ?_⟩
  obtain ⟨a, ha, first⟩ := every x
  obtain ⟨b, hb, last⟩ := every y
  exact first.trans ((vertex a b (Quotient.exact (ha.trans hb.symm)) ha hb).trans last.symm)

end WellNestedWordProblem.FiniteCyclicHierarchy.Complex

#print axioms WellNestedWordProblem.FiniteCyclicHierarchy.Complex.edgePiece_connected
#print axioms WellNestedWordProblem.FiniteCyclicHierarchy.Complex.conePiece_connected
