import WellNestedWordProblem.RelativeSurfaceMaps.OrigamiQuotient
import WellNestedWordProblem.RelativeSurfaceMaps.OneAttachment

/-! The physical graph after folding a pair of open-equivalent darts. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.Origami

open WellNestedWordProblem.GraphPair.Whitehead WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Spanning

variable {I E : Type} {w : Multiword I E} {H : PeripheralGraph w} (A : Origami H)

/-- A single fold selected by the local origami argument. -/
structure FoldStep where
  first : Lit H.E'
  second : Lit H.E'
  different : first ≠ second
  sameOrigin : initialEnd H.src H.dst first = initialEnd H.src H.dst second
  related : A.openSetoid.r first second

namespace FoldStep

variable {A} (F : A.FoldStep)

@[simp] theorem signs : F.first.2 = F.second.2 :=
  congrArg (fun d : WellNestedWordProblem.GraphPair.Direction E => d.2) (A.open_label F.related)

theorem labels : H.label F.first.1 = H.label F.second.1 :=
  congrArg Prod.fst (A.open_label F.related)

theorem physical_ne : F.first.1 ≠ F.second.1 :=
  fun eq => F.different (Prod.ext eq F.signs)

theorem flip_ne : flip F.first ≠ flip F.second := by
  intro same
  exact F.different (by simpa only [flip_twice] using congrArg WellNestedWordProblem.SurfaceGraph.Polygon.flip same)

theorem open_eq : A.openClass F.first = A.openClass F.second := Quotient.sound F.related

theorem flip_closed_eq : A.closedClass (flip F.first) = A.closedClass (flip F.second) := by
  simpa only [A.openClosed_mk] using congrArg A.openClosed F.open_eq

theorem closed_ne (essential : A.Essential) : A.closedClass F.first ≠ A.closedClass F.second :=
  fun eq => F.different (essential.edgeForest.uniqueEdge (Prod.ext F.open_eq eq))

theorem flip_open_ne (essential : A.Essential) :
    A.openClass (flip F.first) ≠ A.openClass (flip F.second) := by
  intro eq
  exact F.closed_ne essential (by
    simpa only [A.openClosed_mk, flip_twice] using congrArg A.openClosed eq)

abbrev firstTerminal := initialEnd H.src H.dst (flip F.first)

abbrev secondTerminal := initialEnd H.src H.dst (flip F.second)

theorem terminal_ne (essential : A.Essential) : F.firstTerminal ≠ F.secondTerminal :=
  A.terminal_ne_of_open essential.vertexForest F.different F.related

theorem terminal_component : A.vertexComponent (F.firstTerminal) =
    A.vertexComponent (F.secondTerminal) :=
  (A.vertexIncidence.edge_component (flip F.first)).trans
    ((congrArg A.vertexIncidence.rightComponent F.flip_closed_eq).trans
      (A.vertexIncidence.edge_component (flip F.second)).symm)

noncomputable def vertices (essential : A.Essential) : AttachmentForest Unit H.V :=
  AttachmentForest.one (F.firstTerminal) (F.secondTerminal) (F.terminal_ne essential)

noncomputable def edges : AttachmentForest Unit H.E' :=
  AttachmentForest.one F.first.1 F.second.1 F.physical_ne

theorem vertices_eq_iff (essential : A.Essential) (u v : H.V) :
    (F.vertices essential).terminal u = (F.vertices essential).terminal v ↔
      u = v ∨ (u = F.firstTerminal ∧ v = F.secondTerminal) ∨
        (u = F.secondTerminal ∧ v = F.firstTerminal) :=
  AttachmentForest.one_terminal_eq_iff _ _ _ _ _

theorem vertexComponent_eq (essential : A.Essential) {u v : H.V}
    (eq : (F.vertices essential).terminal u = (F.vertices essential).terminal v) :
    A.vertexComponent u = A.vertexComponent v :=
  (F.vertices essential).map_eq_of_terminal_eq A.vertexComponent (fun _ => F.terminal_component) eq

private theorem source_target_agree (essential : A.Essential) :
    (F.vertices essential).terminal (H.src F.first.1) =
      (F.vertices essential).terminal (H.src F.second.1) ∧
    (F.vertices essential).terminal (H.dst F.first.1) =
      (F.vertices essential).terminal (H.dst F.second.1) := by
  have origin := congrArg (F.vertices essential).terminal F.sameOrigin
  have terminal := (F.vertices essential).terminal_child ()
  change (F.vertices essential).terminal (initialEnd H.src H.dst (flip F.first)) =
    (F.vertices essential).terminal (initialEnd H.src H.dst (flip F.second)) at terminal
  cases sign : F.first.2
  · have other := F.signs.symm.trans sign
    constructor
    · simpa [initialEnd, WellNestedWordProblem.SurfaceGraph.Polygon.flip, sign, other] using terminal
    · simpa [initialEnd, sign, other] using origin
  · have other := F.signs.symm.trans sign
    constructor
    · simpa [initialEnd, sign, other] using origin
    · simpa [initialEnd, WellNestedWordProblem.SurfaceGraph.Polygon.flip, sign, other] using terminal

/-- The fold inherits the marked visits because its vertex fibres
are contained in the final origami's vertex components. -/
noncomputable def fold (essential : A.Essential) (separated : A.SeparatesVisits) :
    FoldPairs H Unit where
  vertices := F.vertices essential
  edges := F.edges
  source _ := (F.source_target_agree essential).1
  target _ := (F.source_target_agree essential).2
  label _ := F.labels
  separated same phase := separated (F.vertexComponent_eq essential same) phase

variable (essential : A.Essential) (separated : A.SeparatesVisits)

noncomputable abbrev folded := (F.fold essential separated).graph

noncomputable abbrev dartMap : Lit H.E' → Lit (F.folded essential separated).E' :=
  (F.fold essential separated).dartMap

def dartSection (d : Lit (F.folded essential separated).E') : Lit H.E' := (d.1.val,d.2)

theorem dart_section (d : Lit (F.folded essential separated).E') :
    F.dartMap essential separated (F.dartSection essential separated d) = d :=
  Prod.ext (F.edges.terminal_root d.1) rfl

theorem dart_surjective : Function.Surjective (F.dartMap essential separated) :=
  fun d => ⟨F.dartSection essential separated d, F.dart_section essential separated d⟩

theorem vertex_surjective :
    Function.Surjective (F.fold essential separated).projection.vertexMap := by
  change Function.Surjective (F.vertices essential).terminal
  exact fun u => ⟨u.val, (F.vertices essential).terminal_root u⟩

@[simp] theorem dartMap_flip (d : Lit H.E') :
    F.dartMap essential separated (flip d) = flip (F.dartMap essential separated d) := rfl

theorem dartMap_pair :
    F.dartMap essential separated F.first = F.dartMap essential separated F.second :=
  Prod.ext (F.edges.terminal_child ()) F.signs

theorem dartMap_flip_pair :
    F.dartMap essential separated (flip F.first) = F.dartMap essential separated (flip F.second) :=
  congrArg WellNestedWordProblem.SurfaceGraph.Polygon.flip (F.dartMap_pair essential separated)

private theorem aligned_pair {a b : Lit H.E'} (one : a.1 = F.first.1)
    (two : b.1 = F.second.1) (sign : a.2 = b.2) :
    (a = F.first ∧ b = F.second) ∨ (a = flip F.first ∧ b = flip F.second) := by
  by_cases straight : a.2 = F.first.2
  · exact Or.inl ⟨Prod.ext one straight, Prod.ext two (sign.symm.trans (straight.trans F.signs))⟩
  · have rev : a.2 = (!F.first.2) := by
      cases ha : a.2 <;> cases hf : F.first.2 <;> simp_all
    have other : b.2 = (!F.second.2) :=
      sign.symm.trans (rev.trans (congrArg Bool.not F.signs))
    exact Or.inr ⟨Prod.ext one rev, Prod.ext two other⟩

/-- The only nontrivial dart fibres are the selected pair and its
reversed pair. -/
theorem dartMap_eq_iff (a b : Lit H.E') :
    F.dartMap essential separated a = F.dartMap essential separated b ↔
      a = b ∨ (a = F.first ∧ b = F.second) ∨ (a = F.second ∧ b = F.first) ∨
        (a = flip F.first ∧ b = flip F.second) ∨ (a = flip F.second ∧ b = flip F.first) := by
  constructor
  · intro h
    have sign : a.2 = b.2 := congrArg (fun d : Lit (F.folded essential separated).E' => d.2) h
    have edge : F.edges.terminal a.1 = F.edges.terminal b.1 := congrArg Prod.fst h
    rcases (AttachmentForest.one_terminal_eq_iff _ _ _ _ _).mp edge with same | ⟨x,y⟩ | ⟨x,y⟩
    · exact Or.inl (Prod.ext same sign)
    · rcases F.aligned_pair x y sign with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · rcases F.aligned_pair y x sign.symm with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
      · exact Or.inr (Or.inr (Or.inl ⟨h₂,h₁⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h₂,h₁⟩)))
  · rintro (rfl | ⟨ha,hb⟩ | ⟨ha,hb⟩ | ⟨ha,hb⟩ | ⟨ha,hb⟩)
    · rfl
    · rw [ha,hb,F.dartMap_pair]
    · rw [ha,hb,F.dartMap_pair]
    · rw [ha,hb,F.dartMap_flip_pair]
    · rw [ha,hb,F.dartMap_flip_pair]

theorem card_physical_edges :
    Nat.card (F.folded essential separated).E' + 1 = Nat.card H.E' :=
  AttachmentForest.one_card_root F.first.1 F.second.1 F.physical_ne

theorem card_vertices :
    Nat.card (F.folded essential separated).V + 1 = Nat.card H.V :=
  AttachmentForest.one_card_root F.firstTerminal F.secondTerminal (F.terminal_ne essential)

end FoldStep
end WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.Origami

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.Origami.FoldStep.fold
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.Origami.FoldStep.dartMap_eq_iff
