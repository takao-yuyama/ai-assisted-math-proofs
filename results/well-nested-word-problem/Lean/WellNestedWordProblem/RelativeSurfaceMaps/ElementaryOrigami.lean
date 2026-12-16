import WellNestedWordProblem.RelativeSurfaceMaps.OrigamiFoldGraph
import Mathlib.Data.Setoid.Basic

/-! An essential fold determined by a pair of physical darts. Its elementary
origami lets us reuse the existing constructions for folds and loop maps. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph

open SimpleGraph WellNestedWordProblem.GraphPair.Whitehead WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Spanning

variable {I E : Type} {w : Multiword I E}

/-- Two equally labelled darts at a common origin with distinct terminals. -/
structure EssentialFold (H : PeripheralGraph w) where
  first : Lit H.E'
  second : Lit H.E'
  different : first ≠ second
  sameOrigin : initialEnd H.src H.dst first = initialEnd H.src H.dst second
  sameLabel : H.dartLabel first = H.dartLabel second
  distinctTerminals : initialEnd H.src H.dst (flip first) ≠ initialEnd H.src H.dst (flip second)

namespace EssentialFold

variable {H : PeripheralGraph w} (F : EssentialFold H)

abbrev firstTerminal := initialEnd H.src H.dst (flip F.first)

abbrev secondTerminal := initialEnd H.src H.dst (flip F.second)

theorem sameSign : F.first.2 = F.second.2 :=
  congrArg (fun d : WellNestedWordProblem.GraphPair.Direction E => d.2) F.sameLabel

theorem differentEdges : F.first.1 ≠ F.second.1 :=
  fun h => F.different (Prod.ext h F.sameSign)

noncomputable def vertices : AttachmentForest Unit H.V :=
  AttachmentForest.one F.firstTerminal F.secondTerminal F.distinctTerminals

noncomputable def edges : AttachmentForest Unit H.E' :=
  AttachmentForest.one F.first.1 F.second.1 F.differentEdges

private noncomputable def openDarts : AttachmentForest Unit (Lit H.E') :=
  AttachmentForest.one F.first F.second F.different

/-- The elementary origami identifies the selected forward darts in
the open relation, and their opposites in the closed relation. -/
noncomputable def elementary : Origami H where
  openSetoid := Setoid.ker F.openDarts.terminal
  open_label := by
    intro a b h
    change F.openDarts.terminal a = F.openDarts.terminal b at h
    rcases (AttachmentForest.one_terminal_eq_iff _ _ _ _ _).mp h with eq | ⟨ha,hb⟩ | ⟨ha,hb⟩
    · rw [eq]
    · rw [ha, hb, F.sameLabel]
    · rw [ha, hb, F.sameLabel]

theorem open_iff (a b : Lit H.E') :
    F.elementary.openSetoid.r a b ↔
      a = b ∨ (a = F.first ∧ b = F.second) ∨ (a = F.second ∧ b = F.first) :=
  AttachmentForest.one_terminal_eq_iff F.first F.second F.different a b

theorem closed_iff (a b : Lit H.E') :
    F.elementary.closedSetoid.r a b ↔
      a = b ∨ (a = flip F.first ∧ b = flip F.second) ∨ (a = flip F.second ∧ b = flip F.first) := by
  have flipped (u v : Lit H.E') : flip u = v ↔ u = flip v := by
    constructor <;> intro h
    · simpa only [flip_twice] using congrArg WellNestedWordProblem.SurfaceGraph.Polygon.flip h
    · simpa only [flip_twice] using congrArg WellNestedWordProblem.SurfaceGraph.Polygon.flip h
  have injective : Function.Injective (WellNestedWordProblem.SurfaceGraph.Polygon.flip : Lit H.E' → Lit H.E') :=
    fun _ _ eq => by simpa only [flip_twice] using congrArg WellNestedWordProblem.SurfaceGraph.Polygon.flip eq
  change F.elementary.openSetoid.r (flip a) (flip b) ↔ _
  rw [F.open_iff, injective.eq_iff]
  simp only [flipped]

noncomputable def dartKey (a : Lit H.E') : Lit F.edges.Root :=
  (F.edges.terminal a.1, a.2)

theorem keys_pair : F.dartKey F.first = F.dartKey F.second :=
  Prod.ext (F.edges.terminal_child ()) F.sameSign

theorem keys_flip_pair : F.dartKey (flip F.first) = F.dartKey (flip F.second) :=
  congrArg WellNestedWordProblem.SurfaceGraph.Polygon.flip F.keys_pair

private theorem classify_physical_pair {a b : Lit H.E'} (one : a.1 = F.first.1)
    (two : b.1 = F.second.1) (sign : a.2 = b.2) :
    (a = F.first ∧ b = F.second) ∨ (a = flip F.first ∧ b = flip F.second) := by
  by_cases straight : a.2 = F.first.2
  · exact Or.inl ⟨Prod.ext one straight, Prod.ext two (sign.symm.trans (straight.trans F.sameSign))⟩
  · have rev : a.2 = (!F.first.2) := by
      cases ha : a.2 <;> cases hf : F.first.2 <;> simp_all
    exact Or.inr ⟨Prod.ext one rev, Prod.ext two (sign.symm.trans (rev.trans (congrArg Bool.not F.sameSign)))⟩

private theorem key_eq_iff (a b : Lit H.E') :
    F.dartKey a = F.dartKey b ↔ F.elementary.openSetoid.r a b ∨ F.elementary.closedSetoid.r a b := by
  rw [F.open_iff, F.closed_iff]
  constructor
  · intro h
    have sign := congrArg (fun d : Lit F.edges.Root => d.2) h
    have underlying : F.edges.terminal a.1 = F.edges.terminal b.1 := congrArg Prod.fst h
    rcases (AttachmentForest.one_terminal_eq_iff _ _ _ _ _).mp underlying with same | ⟨one,two⟩ | ⟨one,two⟩
    · exact Or.inl (Or.inl (Prod.ext same sign))
    · rcases F.classify_physical_pair one two sign with direct | reversed
      · exact Or.inl (Or.inr (Or.inl direct))
      · exact Or.inr (Or.inr (Or.inl reversed))
    · rcases F.classify_physical_pair two one sign.symm with ⟨direct, other⟩ | ⟨reverse, other⟩
      · exact Or.inl (Or.inr (Or.inr ⟨other,direct⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨other,reverse⟩))
  · rintro ((rfl | ⟨one,two⟩ | ⟨one,two⟩) | (rfl | ⟨one,two⟩ | ⟨one,two⟩))
    · rfl
    · rw [one,two,F.keys_pair]
    · rw [one,two,F.keys_pair]
    · rfl
    · rw [one,two,F.keys_flip_pair]
    · rw [one,two,F.keys_flip_pair]

private theorem edgeComponent_eq_of_key {a b : Lit H.E'} (same : F.dartKey a = F.dartKey b) :
    F.elementary.edgeComponent a = F.elementary.edgeComponent b := by
  let A := F.elementary
  rcases (F.key_eq_iff a b).mp same with opens | closes
  · exact congrArg A.edgeIncidence.leftComponent (Quotient.sound opens)
  · exact (A.edgeIncidence.edge_component a).trans
      ((congrArg A.edgeIncidence.rightComponent (Quotient.sound closes)).trans
        (A.edgeIncidence.edge_component b).symm)

noncomputable def edgeComponents : F.elementary.EdgeComponent ≃ Lit F.edges.Root := by
  let A := F.elementary
  let name := A.edgeIncidence.descend
    (Quotient.lift F.dartKey fun a b h => (F.key_eq_iff a b).mpr (Or.inl h))
    (Quotient.lift F.dartKey fun a b h => (F.key_eq_iff a b).mpr (Or.inr h))
    (fun _ => rfl)
  refine Equiv.ofBijective name ⟨?_, ?_⟩
  · intro p q same
    obtain ⟨a, rfl⟩ := A.edgeComponent_surjective p
    obtain ⟨b, rfl⟩ := A.edgeComponent_surjective q
    exact F.edgeComponent_eq_of_key same
  · rintro ⟨e,b⟩
    exact ⟨A.edgeComponent (e.val,b), Prod.ext (F.edges.terminal_root e) rfl⟩

private theorem vertexKey_of_closed {a b : Lit H.E'} (h : F.elementary.closedSetoid.r a b) :
    F.vertices.terminal (initialEnd H.src H.dst a) =
      F.vertices.terminal (initialEnd H.src H.dst b) := by
  rcases (F.closed_iff a b).mp h with eq | ⟨one,two⟩ | ⟨one,two⟩
  · rw [eq]
  · rw [one,two]
    exact F.vertices.terminal_child ()
  · rw [one,two]
    exact (F.vertices.terminal_child ()).symm

private theorem terminal_component :
    F.elementary.vertexComponent F.firstTerminal = F.elementary.vertexComponent F.secondTerminal := by
  let A := F.elementary
  have closed : A.closedClass (flip F.first) = A.closedClass (flip F.second) :=
    Quotient.sound ((F.closed_iff _ _).mpr (Or.inr (Or.inl ⟨rfl,rfl⟩)))
  exact (A.vertexIncidence.edge_component (flip F.first)).trans
    ((congrArg A.vertexIncidence.rightComponent closed).trans
      (A.vertexIncidence.edge_component (flip F.second)).symm)

noncomputable def vertexComponents : F.elementary.VertexComponent ≃ F.vertices.Root := by
  let A := F.elementary
  let name := A.vertexIncidence.descend F.vertices.terminal
    (Quotient.lift (F.vertices.terminal ∘ initialEnd H.src H.dst)
      fun _ _ h => F.vertexKey_of_closed h)
    (fun _ => rfl)
  refine Equiv.ofBijective name ⟨?_, ?_⟩
  · intro p q same
    obtain ⟨u, rfl⟩ := A.vertexComponent_surjective p
    obtain ⟨v, rfl⟩ := A.vertexComponent_surjective q
    rcases (AttachmentForest.one_terminal_eq_iff _ _ _ _ _).mp same with eq | ⟨one,two⟩ | ⟨one,two⟩
    · rw [eq]
    · rw [one,two]
      exact F.terminal_component
    · rw [one,two]
      exact F.terminal_component.symm
  · intro v
    exact ⟨A.vertexComponent v.val, F.vertices.terminal_root v⟩

@[simp] theorem vertexComponents_mk (v : H.V) :
    F.vertexComponents (F.elementary.vertexComponent v) = F.vertices.terminal v := rfl

theorem elementary_essential : F.elementary.Essential := by
  let A := F.elementary
  let e : A.Open ≃ F.openDarts.Root :=
    Setoid.quotientKerEquivOfSurjective _ (fun a => ⟨a.val,F.openDarts.terminal_root a⟩)
  have opens : Nat.card A.Open + 1 = Nat.card (Lit H.E') :=
    (congrArg (· + 1) (Nat.card_congr e)).trans
      (AttachmentForest.one_card_root F.first F.second F.different)
  have closes : Nat.card A.Open = Nat.card A.Closed := Nat.card_congr A.openClosed
  let edgeComp := Nat.card_congr F.edgeComponents
  let vertexComp := Nat.card_congr F.vertexComponents
  have edgeCount : Nat.card F.edges.Root + 1 = Nat.card H.E' :=
    AttachmentForest.one_card_root _ _ F.differentEdges
  have vertexCount : Nat.card F.vertices.Root + 1 = Nat.card H.V :=
    AttachmentForest.one_card_root _ _ F.distinctTerminals
  have edgeLits : Nat.card (Lit F.edges.Root) + 2 = Nat.card (Lit H.E') := by
    simp only [Lit, Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]
    omega
  refine ⟨?_,?_,?_⟩
  · apply A.edgeIncidence.isForest_of_card_components_add_edges
    change Nat.card A.EdgeComponent + Nat.card (Lit H.E') = Nat.card A.Open + Nat.card A.Closed
    change Nat.card A.EdgeComponent = Nat.card (Lit F.edges.Root) at edgeComp
    omega
  · apply A.vertexIncidence.isForest_of_card_components_add_edges
    change Nat.card A.VertexComponent + Nat.card (Lit H.E') = Nat.card H.V + Nat.card A.Closed
    change Nat.card A.VertexComponent = Nat.card F.vertices.Root at vertexComp
    omega
  · intro e a b one two
    have atOrigin (x y : Lit H.E') (eq : A.openSetoid.r x y) :
        initialEnd H.src H.dst x = initialEnd H.src H.dst y := by
      rcases (F.open_iff x y).mp eq with rfl | ⟨hx,hy⟩ | ⟨hx,hy⟩
      · rfl
      · rw [hx,hy,F.sameOrigin]
      · rw [hx,hy,F.sameOrigin]
    exact congrArg (A.vertexIncidence.without e).leftComponent
      ((atOrigin e a one).symm.trans (atOrigin e b two))

noncomputable def origamiStep : F.elementary.FoldStep where
  first := F.first
  second := F.second
  different := F.different
  sameOrigin := F.sameOrigin
  related := (F.open_iff _ _).mpr (Or.inr (Or.inl ⟨rfl,rfl⟩))

theorem elementary_separates (sep : F.vertices.SeparatesVisits (G := H)) :
    F.elementary.SeparatesVisits :=
  fun eq phase => sep (congrArg F.vertexComponents eq) phase

/-- Realize the physical fold using the elementary origami. -/
noncomputable def fold (sep : F.vertices.SeparatesVisits (G := H)) : FoldPairs H Unit :=
  F.origamiStep.fold F.elementary_essential (F.elementary_separates sep)

end EssentialFold
end WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.EssentialFold.elementary_essential
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.EssentialFold.fold
