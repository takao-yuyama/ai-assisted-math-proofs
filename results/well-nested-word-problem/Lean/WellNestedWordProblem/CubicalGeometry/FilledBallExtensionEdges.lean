import WellNestedWordProblem.CubicalGeometry.FilledBallBoundaryEquivalence

/-! Adjoin the quotient of the missing directions at the outer
layer. The old graph embeds, and every directed label has at
most one incident lift at each site of the extended ball. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter

open MullerSchupp.GroupComparisons (GroupLaw)
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {G : Type} [GroupLaw G] {seeds : List (Set G)} {disc : Discrete seeds} {K : Subgroup G}

theorem filled_square_initial_ne (embed : CellsEmbedded seeds K)
    {a b c d : FilledOrbitGerm disc K} (sq : FilledSquare disc K a b c d) : a≠c :=
  fun eq=>(filled_square_distinct_diagonals disc K embed sq).1 (congrArg (filledGermTarget disc K) eq)

namespace FilledBall

variable {n : ℕ} (B : FilledBall disc K n)
variable (geometry : FilledSquareGeometry disc K) (embed : CellsEmbedded seeds K)

abbrev NewVertex := Quotient (B.boundarySetoid geometry embed)

def newVertex (p : B.Candidate) : B.NewVertex geometry embed := Quotient.mk (B.boundarySetoid geometry embed) p

abbrev ExtendedSite := B.Site ⊕ B.NewVertex geometry embed

def extendedImage : B.ExtendedSite geometry embed→FilledOrbitVertex disc K
  | .inl x => B.image x
  | .inr q => q.lift (fun p=>filledGermTarget disc K p.outgoing) (by
    intro x y eq
    change B.SameNewVertex x y at eq
    rcases eq with rfl|⟨_,_,_,_,_,_,square⟩
    · rfl
    · exact (filled_square_source_tip_agreement disc K square).2.1)

def extendedDepth : B.ExtendedSite geometry embed→ℕ
  | .inl x => B.depth x
  | .inr _ => n+1

def extendedEdge (x : B.ExtendedSite geometry embed) (e : FilledOrbitGerm disc K)
    (y : B.ExtendedSite geometry embed) : Prop :=
  match x,y with
  | .inl a,.inl b => B.edge a e b
  | .inl a,.inr b => ∃ p : B.Candidate,p.parent=a ∧ p.outgoing=e ∧ B.newVertex geometry embed p=b
  | .inr a,.inl b => ∃ p : B.Candidate,p.parent=b ∧ p.outgoing=reverseFilledGerm disc K e ∧ B.newVertex geometry embed p=a
  | .inr _,.inr _ => False

theorem extended_edge_to_new_of_candidate (p : B.Candidate) :
    B.extendedEdge geometry embed (.inl p.parent) p.outgoing (.inr (B.newVertex geometry embed p)) :=
  ⟨p,rfl,rfl,rfl⟩

theorem extended_edge_reverses {x y : B.ExtendedSite geometry embed} {e : FilledOrbitGerm disc K}
    (h : B.extendedEdge geometry embed x e y) : B.extendedEdge geometry embed y (reverseFilledGerm disc K e) x := by
  cases x with
  | inl a =>
    cases y with
    | inl b => exact B.reverse h
    | inr b =>
      obtain ⟨p,src,read,at_⟩ := h
      exact ⟨p,src,read.trans ((filled_germ_reverse_involutive disc K) e).symm,at_⟩
  | inr a =>
    cases y with
    | inl b => exact h
    | inr b => exact h.elim

theorem extended_edge_source {x y : B.ExtendedSite geometry embed} {e : FilledOrbitGerm disc K}
    (h : B.extendedEdge geometry embed x e y) : B.extendedImage geometry embed x=filledGermSource disc K e := by
  cases x with
  | inl a =>
    cases y with
    | inl b => exact B.source h
    | inr b =>
      obtain ⟨p,rfl,rfl,rfl⟩ := h
      exact p.source.symm
  | inr a =>
    cases y with
    | inl b =>
      obtain ⟨p,rfl,read,rfl⟩ := h
      change filledGermTarget disc K p.outgoing=_
      rw [read,filled_germ_reverse_target]
    | inr b => exact h.elim

theorem extended_edge_target {x y : B.ExtendedSite geometry embed} {e : FilledOrbitGerm disc K}
    (h : B.extendedEdge geometry embed x e y) : B.extendedImage geometry embed y=filledGermTarget disc K e :=
  (B.extended_edge_source geometry embed (B.extended_edge_reverses geometry embed h)).trans
    (filled_germ_reverse_source disc K e)

theorem extended_depth_bound (x : B.ExtendedSite geometry embed) : B.extendedDepth geometry embed x≤n+1 := by
  cases x with
  | inl a => exact (B.bounded a).trans (Nat.le_succ n)
  | inr a => exact le_rfl

theorem extended_edge_levels {x y : B.ExtendedSite geometry embed} {e : FilledOrbitGerm disc K}
    (h : B.extendedEdge geometry embed x e y) :
    B.extendedDepth geometry embed x+1=B.extendedDepth geometry embed y ∨ B.extendedDepth geometry embed y+1=B.extendedDepth geometry embed x := by
  cases x with
  | inl a =>
    cases y with
    | inl b => exact B.levels h
    | inr b =>
      obtain ⟨p,rfl,_,_⟩ := h
      exact .inl (congrArg (·+1) p.outer)
  | inr a =>
    cases y with
    | inl b =>
      obtain ⟨p,rfl,_,_⟩ := h
      exact .inr (congrArg (·+1) p.outer)
    | inr b => exact h.elim

theorem candidate_eq_of_new_vertex_and_outgoing {p q : B.Candidate}
    (same : B.newVertex geometry embed p=B.newVertex geometry embed q) (read : p.outgoing=q.outgoing) : p=q := by
  have relate : B.SameNewVertex p q := Quotient.exact same
  rcases relate with eq|⟨u,a,b,ua,ub,depth,sq⟩
  · exact eq
  · have reversed := reverse_two_opposite_paths sq
    exact (filled_square_initial_ne embed reversed (congrArg (reverseFilledGerm disc K) read)).elim

theorem candidate_eq_of_new_vertex_and_parent {p q : B.Candidate}
    (same : B.newVertex geometry embed p=B.newVertex geometry embed q) (parent : p.parent=q.parent) : p=q := by
  have relate : B.SameNewVertex p q := Quotient.exact same
  rcases relate with eq|⟨u,a,b,ua,ub,depth,sq⟩
  · exact eq
  · exact (filled_square_initial_ne embed sq (B.unique_label (parent ▸ ua) ub)).elim

theorem extended_edge_unique_target {x y z : B.ExtendedSite geometry embed} {e : FilledOrbitGerm disc K}
    (h : B.extendedEdge geometry embed x e y) (h' : B.extendedEdge geometry embed x e z) : y=z := by
  cases x with
  | inl a =>
    cases y with
    | inl b =>
      cases z with
      | inl c => exact congrArg Sum.inl (B.unique h h')
      | inr c =>
        obtain ⟨p,rfl,rfl,_⟩ := h'
        exact (p.missing ⟨b,h⟩).elim
    | inr b =>
      cases z with
      | inl c =>
        obtain ⟨p,rfl,rfl,_⟩ := h
        exact (p.missing ⟨c,h'⟩).elim
      | inr c =>
        obtain ⟨p,ps,pe,rfl⟩ := h
        obtain ⟨q,qs,qe,rfl⟩ := h'
        exact congrArg (fun t=>Sum.inr (B.newVertex geometry embed t))
          (Candidate.ext (ps.trans qs.symm) (pe.trans qe.symm))
  | inr a =>
    cases y with
    | inr b => exact h.elim
    | inl b =>
      cases z with
      | inr c => exact h'.elim
      | inl c =>
        obtain ⟨p,rfl,pe,rfl⟩ := h
        obtain ⟨q,rfl,qe,eq⟩ := h'
        have pq := B.candidate_eq_of_new_vertex_and_outgoing geometry embed eq.symm (pe.trans qe.symm)
        exact congrArg (fun t=>Sum.inl t.parent) pq

private theorem old_to_new_label_unique {a : B.Site} {z : B.NewVertex geometry embed} {e f : FilledOrbitGerm disc K}
    (h : B.extendedEdge geometry embed (.inl a) e (.inr z)) (h' : B.extendedEdge geometry embed (.inl a) f (.inr z)) : e=f := by
  obtain ⟨p,ps,pe,rfl⟩ := h
  obtain ⟨q,qs,qf,eq⟩ := h'
  have pq := B.candidate_eq_of_new_vertex_and_parent geometry embed eq.symm (ps.trans qs.symm)
  exact pe.symm.trans ((congrArg Candidate.outgoing pq).trans qf)

theorem extended_parallel_edges_same_label {x y : B.ExtendedSite geometry embed} {e f : FilledOrbitGerm disc K}
    (h : B.extendedEdge geometry embed x e y) (h' : B.extendedEdge geometry embed x f y) : e=f := by
  cases x with
  | inl a =>
    cases y with
    | inl b => exact B.unique_label h h'
    | inr b => exact B.old_to_new_label_unique geometry embed h h'
  | inr a =>
    cases y with
    | inl b =>
      exact (filled_germ_reverse_involutive disc K).injective
        (B.old_to_new_label_unique geometry embed (B.extended_edge_reverses geometry embed h)
          (B.extended_edge_reverses geometry embed h'))
    | inr b => exact h.elim

theorem extended_outgoing_exists (x : B.ExtendedSite geometry embed) (e : FilledOrbitGerm disc K)
    (inside : B.extendedDepth geometry embed x<n+1) (source : filledGermSource disc K e=B.extendedImage geometry embed x) :
    ∃ y,B.extendedEdge geometry embed x e y := by
  cases x with
  | inr a => exact (Nat.lt_irrefl (n+1) inside).elim
  | inl a =>
    by_cases earlier : B.depth a<n
    · obtain ⟨b,ab⟩ := B.full_inside a e earlier source
      exact ⟨.inl b,ab⟩
    · by_cases present : ∃ b,B.edge a e b
      · obtain ⟨b,ab⟩ := present
        exact ⟨.inl b,ab⟩
      · let p : B.Candidate := ⟨a,e,Nat.le_antisymm (B.bounded a) (Nat.le_of_not_gt earlier),source,present⟩
        exact ⟨.inr (B.newVertex geometry embed p),B.extended_edge_to_new_of_candidate geometry embed p⟩

end FilledBall

end
end WellNestedWordProblem.Geometry.Walls.CubicalCenter

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.FilledBall.extended_edge_unique_target
