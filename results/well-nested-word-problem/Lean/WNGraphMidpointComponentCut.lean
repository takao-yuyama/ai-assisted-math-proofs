import WellNestedWordProblem.AnnulusSplitting.NormalTriangles

/-! An integral potential selecting one component of a midpoint graph
determines a cut with precisely the edges of that component as boundary. -/

namespace WellNestedWordProblem.GraphEnds

open Set SimpleGraph

variable {V : Type} {D : SimpleGraph V} {S U : Set V} {faces : Set (Set V)}

theorem componentCrossingEdges_subset {M : SimpleGraph (crossingEdges D S)}
    (C : M.ConnectedComponent) : componentCrossingEdges C ⊆ crossingEdges D S := by
  rintro _ ⟨e,_,rfl⟩
  exact e.property

theorem crossingEdges_eq_of_preconnected {M : SimpleGraph (crossingEdges D S)}
    (joined : M.Preconnected) (C : M.ConnectedComponent) :
    crossingEdges D S = componentCrossingEdges C := by
  apply Subset.antisymm ?_ (componentCrossingEdges_subset C)
  intro q hq
  let e : crossingEdges D S := ⟨q,hq⟩
  apply (mem_componentCrossingEdges_iff C e).mpr
  exact C.ind (fun f => ConnectedComponent.sound (joined f e))

theorem selectedCrossing_eq_zero_of_same_side (A : Set (V × V)) {x y : V}
    (same : x ∈ S ↔ y ∈ S) : selectedCrossing S A x y = 0 := by
  classical
  by_cases hx : x ∈ S
  · simp [selectedCrossing,hx,same.mp hx]
  · simp [selectedCrossing,hx,mt same.mpr hx]

/-- Across a selected edge the potential drops by one. On a component,
the potentials at corresponding ends of the crossed edges are constant. -/
theorem component_potential_at_endpoints
    (C : (normalMidpointGraphOn D S faces).ConnectedComponent) (h : V → ℤ)
    (along : ∀ ⦃x y⦄, D.Adj x y →
      selectedCrossing S (componentCrossingEdges C) x y = h y - h x)
    (e f : C) :
    h f.val.val.1 = h e.val.val.1 ∧ h f.val.val.2 = h e.val.val.1 - 1 := by
  classical
  have drop (p : C) : h p.val.val.2 = h p.val.val.1 - 1 := by
    have contains : p.val.val ∈ componentCrossingEdges C := ⟨p.val,p.property,rfl⟩
    have minus_one : selectedCrossing S (componentCrossingEdges C) p.val.val.1 p.val.val.2 = -1 := by
      simp [selectedCrossing,p.val.property.2.1,p.val.property.2.2,contains]
    have change_h := along p.val.property.1
    rw [minus_one] at change_h
    omega
  have same_height {x y : V} (adj : D.Adj x y) (same : x ∈ S ↔ y ∈ S) :
      h x = h y := by
    have equal := along adj
    rw [selectedCrossing_eq_zero_of_same_side _ same] at equal
    omega
  have edge {p q : C} (adj : C.toSimpleGraph.Adj p q) : h q.val.val.1 = h p.val.val.1 := by
    change (normalMidpointGraphOn D S faces).Adj p.val q.val at adj
    rcases adj with ⟨same,_,_⟩ | ⟨_,adj,_⟩
    · exact congrArg h same.symm
    · exact (same_height adj (iff_of_true p.val.property.2.1 q.val.property.2.1)).symm
  have walk_eq {p q : C} (w : C.toSimpleGraph.Walk p q) : h q.val.val.1 = h p.val.val.1 := by
    induction w with
    | nil => rfl
    | cons adj _ ih => exact ih.trans (edge adj)
  obtain ⟨path⟩ := (C.connected_toSimpleGraph).preconnected e f
  have eq := walk_eq path
  exact ⟨eq,by rw [drop f,eq]⟩

/-- Cut the primitive at the integer attained at the entering ends of
the tracked edges. This selects exactly that component's directed edges. -/
theorem threshold_crossingEdges_eq_component
    (C : (normalMidpointGraphOn D S faces).ConnectedComponent) (h : V → ℤ)
    (along : ∀ ⦃x y⦄, D.Adj x y →
      selectedCrossing S (componentCrossingEdges C) x y = h y - h x)
    (e : C) :
    crossingEdges D {x | h e.val.val.1 ≤ h x} = componentCrossingEdges C := by
  classical
  ext pair
  rcases pair with ⟨x,y⟩
  constructor
  · rintro ⟨adj,hx,hy⟩
    have value := along adj
    have neg : selectedCrossing S (componentCrossingEdges C) x y < 0 := by
      rw [value]
      exact sub_neg.mpr ((lt_of_not_ge hy).trans_le hx)
    unfold selectedCrossing at neg
    split at neg
    · rename_i yes
      exact yes.2.2
    · split at neg <;> omega
  · rintro ⟨p,mem,eq⟩
    have values := component_potential_at_endpoints C h along e ⟨p,mem⟩
    have hy : h p.val.2 < h e.val.val.1 := by
      have height_y : h p.val.2 = h e.val.val.1 - 1 := values.2
      omega
    rw [← eq]
    exact ⟨p.property.1,le_of_eq values.1.symm,not_le.mpr hy⟩

private theorem reaches_crossingEdge {x y : V} (p : D.Walk x y) (hx : x ∈ U) (hy : y ∉ U) :
    ∃ e : crossingEdges D U, (D.induce U).Reachable ⟨x,hx⟩ ⟨e.val.1,e.property.2.1⟩ := by
  classical
  induction p with
  | nil => exact (hy hx).elim
  | @cons x z y adj _ ih =>
    by_cases hz : z ∈ U
    · obtain ⟨e,reached⟩ := ih hz hy
      have step : (D.induce U).Adj ⟨x,hx⟩ ⟨z,hz⟩ := adj
      exact ⟨e,step.reachable.trans reached⟩
    · exact ⟨⟨(x,z),adj,hx,hz⟩,Reachable.refl _⟩

private theorem preconnected_of_crossingEdges_reachable (connected : D.Preconnected)
    (outside : Uᶜ.Nonempty)
    (reach : ∀ e f : crossingEdges D U,
      (D.induce U).Reachable ⟨e.val.1,e.property.2.1⟩ ⟨f.val.1,f.property.2.1⟩) :
    (D.induce U).Preconnected := by
  obtain ⟨z,hz⟩ := outside
  intro x y
  obtain ⟨p⟩ := connected x.val z
  obtain ⟨q⟩ := connected y.val z
  obtain ⟨e,from_x⟩ := reaches_crossingEdge p x.property hz
  obtain ⟨f,from_y⟩ := reaches_crossingEdge q y.property hz
  exact from_x.trans ((reach e f).trans from_y.symm)

private theorem reachable_map_of_edge_or_eq {X Y : Type} {E : SimpleGraph X} {F : SimpleGraph Y}
    (f : X → Y) (step : ∀ ⦃x y⦄, E.Adj x y → f x = f y ∨ F.Adj (f x) (f y))
    {x y : X} (r : E.Reachable x y) : F.Reachable (f x) (f y) := by
  obtain ⟨w⟩ := r
  induction w with
  | nil => exact Reachable.refl _
  | cons adj _ ih =>
    rcases step adj with eq | next
    · exact eq.symm ▸ ih
    · exact next.reachable.trans ih

/-- A cut whose boundary is one normal midpoint component has two
connected sides. A walk out of either side meets the component, and
the corresponding endpoints of any two edges of the component can
be joined along that side. -/
theorem preconnected_sides_of_component_crossingEdges (connected : D.Preconnected)
    (C : (normalMidpointGraphOn D S faces).ConnectedComponent)
    (edges : crossingEdges D U = componentCrossingEdges C) :
    (D.induce U).Preconnected ∧ (D.induce Uᶜ).Preconnected := by
  classical
  let eOf (p : C) : crossingEdges D U := ⟨p.val.val,edges.symm ▸ ⟨p.val,p.property,rfl⟩⟩
  let left (p : C) : U := ⟨p.val.val.1,(eOf p).property.2.1⟩
  let right (p : C) : ↑(Uᶜ) := ⟨p.val.val.2,(eOf p).property.2.2⟩
  let selected (p : crossingEdges D U) : C := by
    have member : p.val ∈ componentCrossingEdges C := edges ▸ p.property
    exact ⟨⟨p.val,by obtain ⟨q,_,eq⟩ := member; rw [← eq]; exact q.property⟩,
      (C.mem_supp_iff _).mpr ((mem_componentCrossingEdges_iff C _).mp member).symm⟩
  have left_step {p q : C} (adj : C.toSimpleGraph.Adj p q) :
      left p = left q ∨ (D.induce U).Adj (left p) (left q) := by
    change (normalMidpointGraphOn D S faces).Adj p.val q.val at adj
    rcases adj with ⟨same,_,_⟩ | ⟨_,adj,_⟩
    · exact Or.inl (Subtype.ext same)
    · exact Or.inr adj
  have right_step {p q : C} (adj : C.toSimpleGraph.Adj p q) :
      right p = right q ∨ (D.induce Uᶜ).Adj (right p) (right q) := by
    change (normalMidpointGraphOn D S faces).Adj p.val q.val at adj
    rcases adj with ⟨_,adj,_⟩ | ⟨same,_,_⟩
    · exact Or.inr adj
    · exact Or.inl (Subtype.ext same)
  have path := C.connected_toSimpleGraph.preconnected
  obtain ⟨q,hq⟩ := C.nonempty_supp
  let sample := eOf ⟨q,hq⟩
  refine ⟨preconnected_of_crossingEdges_reachable connected ⟨sample.val.2,sample.property.2.2⟩ ?_,
    preconnected_of_crossingEdges_reachable connected ⟨sample.val.1,by simpa using sample.property.2.1⟩ ?_⟩
  · intro e f
    exact reachable_map_of_edge_or_eq (E := C.toSimpleGraph) (F := D.induce U) left
      (fun {_ _} adj => left_step adj) (path (selected e) (selected f))
  · let reverse (p : crossingEdges D Uᶜ) : crossingEdges D U :=
      ⟨p.val.swap,p.property.1.symm,by simpa using p.property.2.2,p.property.2.1⟩
    intro e f
    exact reachable_map_of_edge_or_eq (E := C.toSimpleGraph) (F := D.induce Uᶜ) right
      (fun {_ _} adj => right_step adj) (path (selected (reverse e)) (selected (reverse f)))

private theorem crossingNumber_eq_ite (T : Set V) {x y : V} (adj : D.Adj x y) :
    crossingNumber T x y =
      open Classical in if (x,y) ∈ crossingEdges D T then -1
      else if (y,x) ∈ crossingEdges D T then 1 else 0 := by
  classical
  by_cases hx : x ∈ T <;> by_cases hy : y ∈ T <;>
    simp [crossingNumber,cutValue,crossingEdges,adj,adj.symm,hx,hy]

/-- A nonempty oriented edge boundary determines its side in a
connected graph. -/
theorem eq_of_crossingEdges_eq (connected : D.Preconnected) (nonempty : (crossingEdges D S).Nonempty)
    (same : crossingEdges D S = crossingEdges D U) : S = U := by
  classical
  obtain ⟨⟨b,c⟩,edge⟩ := nonempty
  have inS := edge.2.1
  have inU := (show (b,c) ∈ crossingEdges D U from same ▸ edge).2.1
  have walk_eq {x y : V} (p : D.Walk x y) :
      crossingNumber S x y = crossingNumber U x y := by
    induction p with
    | nil => simp [crossingNumber]
    | @cons x z y adj _ ih =>
      have edge_eq : crossingNumber S x z = crossingNumber U x z := by
        rw [crossingNumber_eq_ite S adj,crossingNumber_eq_ite U adj,same]
      simp only [crossingNumber]
      simp only [crossingNumber] at edge_eq ih
      omega
  ext x
  obtain ⟨p⟩ := connected b x
  have eq := walk_eq p
  by_cases hx : x ∈ S <;> by_cases hy : x ∈ U <;>
    simp [crossingNumber,cutValue,inS,inU,hx,hy] at eq ⊢

private theorem mem_iff_of_reachable {X : Type} {E : SimpleGraph X}
    (P : X → Prop) (constant : ∀ ⦃x y⦄, E.Adj x y → (P x ↔ P y))
    {x y : X} (reach : E.Reachable x y) : P x ↔ P y := by
  obtain ⟨p⟩ := reach
  induction p with
  | nil => rfl
  | cons adj _ ih => exact (constant adj).trans ih

/-- Knowing the unoriented set of crossing edges determines the cut
up to interchanging the two sides. -/
theorem eq_or_compl_of_agreement_on_edges (connected : D.Preconnected)
    (agree : ∀ ⦃x y⦄, D.Adj x y → ((x ∈ S ↔ y ∈ S) ↔ (x ∈ U ↔ y ∈ U))) :
    U = S ∨ U = Sᶜ := by
  classical
  by_cases empty : IsEmpty V
  · exact Or.inl (Set.eq_empty_of_isEmpty _ |>.trans (Set.eq_empty_of_isEmpty _).symm)
  let _ : Nonempty V := not_isEmpty_iff.mp empty
  let x : V := Classical.choice inferInstance
  have constant {u v : V} (edge : D.Adj u v) :
      (u ∈ U ↔ u ∈ S) ↔ (v ∈ U ↔ v ∈ S) := by
    have along := agree edge
    tauto
  have all (y : V) : (x ∈ U ↔ x ∈ S) ↔ (y ∈ U ↔ y ∈ S) :=
    mem_iff_of_reachable (fun p : V => p ∈ U ↔ p ∈ S) (fun {_ _} e => constant e) (connected x y)
  by_cases same : x ∈ U ↔ x ∈ S
  · exact Or.inl (Set.ext (fun y => (all y).mp same))
  · right
    ext y
    have flipped : ¬ (y ∈ U ↔ y ∈ S) := mt (all y).mpr same
    change y ∈ U ↔ y ∉ S
    tauto

private theorem subset_or_disjoint_of_no_crossing {T : Set V}
    (side : (D.induce T).Preconnected)
    (no : ∀ ⦃x y⦄, (x,y) ∈ crossingEdges D U → x ∉ T) :
    T ⊆ U ∨ Disjoint T U := by
  classical
  have inside {x y : T} (adj : (D.induce T).Adj x y) : x.val ∈ U ↔ y.val ∈ U := by
    constructor
    · intro hx
      by_contra hy
      exact no ⟨adj,hx,hy⟩ x.property
    · intro hy
      by_contra hx
      exact no ⟨adj.symm,hy,hx⟩ y.property
  by_cases h : ∃ x ∈ T, x ∈ U
  · obtain ⟨x,hx,hit⟩ := h
    exact Or.inl (fun y hy => (mem_iff_of_reachable (fun p : T => p.val ∈ U)
      (fun {_ _} adj => inside adj) (side ⟨x,hx⟩ ⟨y,hy⟩)).mp hit)
  · exact Or.inr (Set.disjoint_left.mpr (fun x hx hy => h ⟨x,hx,hy⟩))

/-- If a second cut does not cross any of the edges of a connected
track boundary, the two cuts are nested. The ends of the track edges
are all on one side of the second cut, whose other side is connected. -/
theorem compatible_of_uncrossed_component_boundary
    (C : (normalMidpointGraphOn D S faces).ConnectedComponent)
    (edges : crossingEdges D U = componentCrossingEdges C)
    {T : Set V} (inside : (D.induce T).Preconnected) (outside : (D.induce Tᶜ).Preconnected)
    (avoid : ∀ ⦃x y⦄, (x,y) ∈ crossingEdges D U → (x ∈ T ↔ y ∈ T)) :
    Disjoint U T ∨ U ⊆ T ∨ T ⊆ U ∨ U ∪ T = univ := by
  classical
  let colour (p : C) : Prop := p.val.val.1 ∈ T
  have both (p : C) : colour p ↔ p.val.val.2 ∈ T :=
    avoid (edges.symm ▸ ⟨p.val,p.property,rfl⟩)
  have step {p q : C} (adj : C.toSimpleGraph.Adj p q) : colour p ↔ colour q := by
    change (normalMidpointGraphOn D S faces).Adj p.val q.val at adj
    rcases adj with ⟨same,_,_⟩ | ⟨same,_,_⟩
    · change p.val.val.1 ∈ T ↔ q.val.val.1 ∈ T
      rw [same]
    · exact (both p).trans ((by rw [same] : p.val.val.2 ∈ T ↔ q.val.val.2 ∈ T).trans (both q).symm)
  obtain ⟨q,hq⟩ := C.nonempty_supp
  let ref : C := ⟨q,hq⟩
  have colour_all {x y : V} (cross : (x,y) ∈ crossingEdges D U) : x ∈ T ↔ colour ref := by
    have member : (x,y) ∈ componentCrossingEdges C := edges ▸ cross
    obtain ⟨e,he,eq⟩ := member
    have agree := mem_iff_of_reachable colour (fun {_ _} adj => step adj)
      (C.connected_toSimpleGraph.preconnected ⟨e,he⟩ ref)
    change e.val.1 ∈ T ↔ colour ref at agree
    rwa [congrArg Prod.fst eq] at agree
  by_cases inT : colour ref
  · have none {x y : V} (cross : (x,y) ∈ crossingEdges D U) : x ∉ Tᶜ :=
      fun out => out ((colour_all cross).mpr inT)
    rcases subset_or_disjoint_of_no_crossing outside (fun {_ _} e => none e) with inc | apart
    · exact Or.inr (Or.inr (Or.inr (eq_univ_of_forall (fun x => by
        by_cases h : x ∈ T
        · exact Or.inr h
        · exact Or.inl (inc h)))))
    · refine Or.inr (Or.inl (fun x hx => ?_))
      by_contra out
      exact Set.disjoint_left.mp apart out hx
  · have none {x y : V} (cross : (x,y) ∈ crossingEdges D U) : x ∉ T :=
      fun hit => inT ((colour_all cross).mp hit)
    rcases subset_or_disjoint_of_no_crossing inside (fun {_ _} e => none e) with inc | apart
    · exact Or.inr (Or.inr (Or.inl inc))
    · exact Or.inl apart.symm

end WellNestedWordProblem.GraphEnds
