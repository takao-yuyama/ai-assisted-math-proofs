import WellNestedWordProblem.MalnormalSpecialQuotients.BasedIntersectionCover

/-! When every edge lies in one of two pieces, a walk from one
piece to the other has an initial segment ending on their seam. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients

variable {V : Type} (X : SimpleGraph V) (A B : Set V)

theorem reach_seam_of_two_graph_pieces
    (edges : ∀ {x y}, x∈A∪B → y∈A∪B → X.Adj x y → (x∈A ∧ y∈A) ∨ (x∈B ∧ y∈B))
    {x y : ↥(A∪B)} (p : (X.induce (A∪B)).Walk x y) (hx : x.val∈B) (hy : y.val∈A) :
    ∃ z : B, z.val∈A ∧ (X.induce B).Reachable ⟨x.val,hx⟩ z := by
  classical
  induction p with
  | @nil a => exact ⟨⟨a.val,hx⟩,hy,SimpleGraph.Reachable.refl _⟩
  | @cons a b c ab _ ih =>
    by_cases here : a.val∈A
    · exact ⟨⟨a.val,hx⟩,here,SimpleGraph.Reachable.refl _⟩
    · have following : b.val∈B := by
        rcases edges a.property b.property ab with h|h
        · exact (here h.1).elim
        · exact h.2
      obtain ⟨z,onBoth,tail⟩ := ih following hy
      have head : (X.induce B).Adj ⟨a.val,hx⟩ ⟨b.val,following⟩ := ab
      exact ⟨z,onBoth,head.reachable.trans tail⟩

theorem graph_piece_connected_if_seam_connected
    (edges : ∀ {x y}, x∈A∪B → y∈A∪B → X.Adj x y → (x∈A ∧ y∈A) ∨ (x∈B ∧ y∈B))
    (allConnected : (X.induce (A∪B)).Preconnected) (base : (A∩B).Nonempty)
    (seamConnected : (X.induce (A∩B)).Preconnected) : (X.induce B).Preconnected := by
  intro x y
  obtain ⟨p,hp⟩ := base
  have join (w : B) : ∃ z : B, z.val∈A ∧ (X.induce B).Reachable w z := by
    obtain ⟨path⟩ := allConnected ⟨w.val,Or.inr w.property⟩ ⟨p,Or.inl hp.1⟩
    exact reach_seam_of_two_graph_pieces X A B edges path w.property hp.1
  obtain ⟨u,hu,xu⟩ := join x
  obtain ⟨v,hv,yv⟩ := join y
  let f : (X.induce (A∩B)) →g (X.induce B) := ⟨fun w => ⟨w.val,w.property.2⟩,fun h => h⟩
  have onSeam : (X.induce B).Reachable u v :=
    (seamConnected ⟨u.val,⟨hu,u.property⟩⟩ ⟨v.val,⟨hv,v.property⟩⟩).map f
  exact xu.trans (onSeam.trans yv.symm)

theorem graph_piece_intersection_connected (Q : Set V)
    (edges : ∀ {x y}, x∈A∪B → y∈A∪B → X.Adj x y → (x∈A ∧ y∈A) ∨ (x∈B ∧ y∈B))
    (allConnected : (X.induce ((A∪B)∩Q)).Preconnected) (base : ((A∩B)∩Q).Nonempty)
    (seamConnected : (X.induce ((A∩B)∩Q)).Preconnected) : (X.induce (B∩Q)).Preconnected := by
  have both : (A∩Q)∪(B∩Q)=(A∪B)∩Q := Set.union_inter_distrib_right .. |>.symm
  have seam : (A∩Q)∩(B∩Q)=(A∩B)∩Q := by
    ext z
    constructor
    · rintro ⟨⟨ha,hq⟩,hb,_⟩
      exact ⟨⟨ha,hb⟩,hq⟩
    · rintro ⟨⟨ha,hb⟩,hq⟩
      exact ⟨⟨ha,hq⟩,⟨hb,hq⟩⟩
  refine graph_piece_connected_if_seam_connected X (A∩Q) (B∩Q) ?_
    (both.symm ▸ allConnected) (seam.symm ▸ base) (seam.symm ▸ seamConnected)
  intro x y hx hy adj
  have hx' : x∈(A∪B)∩Q := both ▸ hx
  have hy' : y∈(A∪B)∩Q := both ▸ hy
  rcases edges hx'.1 hy'.1 adj with ab|cd
  · exact .inl ⟨⟨ab.1,hx'.2⟩,⟨ab.2,hy'.2⟩⟩
  · exact .inr ⟨⟨cd.1,hx'.2⟩,⟨cd.2,hy'.2⟩⟩

end WellNestedWordProblem.MalnormalSpecialQuotients

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.graph_piece_intersection_connected
