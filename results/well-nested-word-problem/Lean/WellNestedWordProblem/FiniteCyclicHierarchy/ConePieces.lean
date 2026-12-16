import WellNestedWordProblem.FiniteCyclicHierarchy.ConeCut

/-! Exactness descends to each cone piece. The incidence potentials
retract the edges onto the selected piece, sending all sides of any
outside triangle to the same edge. -/

namespace WellNestedWordProblem.FiniteCyclicHierarchy.Complex

open SimpleGraph
variable {V : Type} (X : Complex V)

theorem coneGraph_acyclic (exactness : X.Exact) : X.coneGraph.IsAcyclic := by
  classical
  apply acyclic_of_cuts
  have cut (e : X.SideEdge) (C : X.ConeBlock) (inc : X.ConeIncident C e) :
      ∃ q : X.SideEdge ⊕ X.ConeBlock → ZMod 2, q (.inl e) ≠ q (.inr C) ∧
        ∀ ⦃u v⦄, X.coneGraph.Adj u v → s(u, v) ≠ s(Sum.inl e, Sum.inr C) → q u = q v := by
    obtain ⟨p, k, h⟩ := X.exists_cone_incidence_potential exactness e C
    let f := Sum.elim p k
    have different : f (.inl e) ≠ f (.inr C) := by
      intro same
      have eq := h e C inc
      change p e = k C at same
      simp [same, add_self_modTwo] at eq
    have edge (d : X.SideEdge) (c : X.ConeBlock) (adj : X.ConeIncident c d)
        (ne : ¬(d = e ∧ c = C)) : p d = k c := by
      have eq : p d + k c = 0 := by simpa only [ite_eq_right ne] using h d c adj
      simpa only [add_zero] using add_eq_iff_eq_add.mp eq
    refine ⟨f, different, ?_⟩
    rintro (d|c) (d'|c') adj avoids
    · exact adj.elim
    · exact edge d c' adj (fun ⟨rfl, rfl⟩ => avoids rfl)
    · exact (edge d' c adj (fun ⟨rfl, rfl⟩ => avoids Sym2.eq_swap)).symm
    · exact adj.elim
  rintro (e|C) (d|D) inc
  · exact inc.elim
  · exact cut e D inc
  · obtain ⟨f, diff, distinguishes⟩ := cut d C inc
    exact ⟨f, Ne.symm diff, fun {_ _} h ne => distinguishes h (fun eq => ne (eq.trans Sym2.eq_swap))⟩
  · exact inc.elim

private theorem edgeIndex_of_dart (e : X.graph.Dart) : X.sideEdge e.adj = ⟨e.edge, e.edge_mem⟩ := rfl

/-- Inside one edge component the incidence graph of cone components and
edges is connected. -/
theorem coneGraph_preconnected (single : ∀ e d : X.graph.Dart, X.block e = X.block d) :
    X.coneGraph.Preconnected := by
  have join (e d : X.graph.Dart) : X.coneGraph.Reachable (.inl (X.sideEdge e.adj)) (.inl (X.sideEdge d.adj)) := by
    have eq := Quotient.exact (s := X.edgeBlockSetoid) (single e d)
    change Relation.EqvGen X.EdgeStep e d at eq
    induction eq with
    | rel e d hd =>
      rcases hd with same | ⟨x, y, z, face, first, second⟩
      · have ids : X.sideEdge e.adj = X.sideEdge d.adj := Subtype.ext same
        rw [ids]
      · let t := X.ordered face
        have edge₁ : X.coneGraph.Adj (.inl (X.sideEdge e.adj)) (.inr (X.cone t)) := ⟨t, rfl, first⟩
        have edge₂ : X.coneGraph.Adj (.inr (X.cone t)) (.inl (X.sideEdge d.adj)) := ⟨t, rfl, second⟩
        exact edge₁.reachable.trans edge₂.reachable
    | refl => exact Reachable.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ first second => exact first.trans second
  have comesFrom (v : X.SideEdge ⊕ X.ConeBlock) :
      ∃ d : X.graph.Dart, X.coneGraph.Reachable v (.inl (X.sideEdge d.adj)) := by
    cases v with
    | inl edge =>
      obtain ⟨x, y, adj, rfl⟩ := X.sideEdge_rep edge
      exact ⟨X.dart adj, Reachable.rfl⟩
    | inr block =>
      induction block using Quotient.inductionOn with
      | _ t =>
        let d := X.dart (X.side t.property)
        have adjacent : X.coneGraph.Adj (.inr (X.cone t)) (.inl (X.sideEdge d.adj)) :=
          ⟨t, rfl, Or.inl rfl⟩
        exact ⟨d, adjacent.reachable⟩
  intro u v
  obtain ⟨c, first⟩ := comesFrom u
  obtain ⟨d, last⟩ := comesFrom v
  exact first.trans ((join c d).trans last.symm)

theorem coneGraph_tree (exactness : X.Exact) (nonempty : Nonempty X.OrderedFace)
    (single : ∀ e d : X.graph.Dart, X.block e = X.block d) : X.coneGraph.IsTree := by
  let _ : Nonempty (X.SideEdge ⊕ X.ConeBlock) := ⟨.inr (X.cone nonempty.some)⟩
  exact ⟨⟨X.coneGraph_preconnected single⟩, X.coneGraph_acyclic exactness⟩

private theorem exists_edge_retraction (exactness : X.Exact) (C : X.ConeBlock) :
    ∃ r : X.SideEdge → X.SideEdge,
      (∀ e, X.ConeIncident C e → r e = e) ∧
      ∀ t : X.OrderedFace, X.cone t ≠ C →
        ∀ e d, X.OnFace e t → X.OnFace d t → r e = r d := by
  classical
  choose edgeValue coneValue equation using fun e₀ => X.exists_cone_incidence_potential exactness e₀ C
  let code (e : X.SideEdge) (key : X.SideEdge) := edgeValue key e + coneValue key C
  let indicator (e : X.SideEdge) (key : X.SideEdge) : ZMod 2 := if e = key then 1 else 0
  have distinguishes : Function.Injective indicator := by
    intro e d eq
    have atKey := congrFun eq e
    by_contra ne
    simp [indicator, Ne.symm ne] at atKey
  obtain ⟨t⟩ : Nonempty X.OrderedFace := ⟨C.out⟩
  let _ : Nonempty X.SideEdge := ⟨X.sideEdge (X.side t.property)⟩
  let r (e : X.SideEdge) := Function.invFun indicator (code e)
  refine ⟨r, ?_, ?_⟩
  · intro e real
    have reads : code e = indicator e := by
      funext key
      simpa only [code, indicator, and_true] using equation key e C real
    change Function.invFun indicator (code e) = e
    rw [reads]
    exact Function.leftInverse_invFun distinguishes e
  · intro t outside e d first second
    have same : code e = code d := by
      funext key
      have a : edgeValue key e + coneValue key (X.cone t) = 0 := by
        simpa [outside] using equation key e (X.cone t) ⟨t, rfl, first⟩
      have b : edgeValue key d + coneValue key (X.cone t) = 0 := by
        simpa [outside] using equation key d (X.cone t) ⟨t, rfl, second⟩
      exact congrArg (fun q => q + coneValue key C) (add_right_cancel (a.trans b.symm))
    exact congrArg (Function.invFun indicator) same

def InCone (C : X.ConeBlock) (x y : V) : Prop :=
  ∃ adj : X.graph.Adj x y, X.ConeIncident C (X.sideEdge adj)

theorem InCone.symm {X : Complex V} {C : X.ConeBlock} {x y : V} (h : X.InCone C x y) :
    X.InCone C y x := by
  obtain ⟨adj, hit⟩ := h
  exact ⟨adj.symm, X.sideEdge_symm adj |>.symm ▸ hit⟩

abbrev ConeVertex (C : X.ConeBlock) := {v : V // ∃ w, X.InCone C v w}

def conePiece (C : X.ConeBlock) : Complex (X.ConeVertex C) where
  graph :=
    { Adj := fun x y => X.InCone C x.val y.val
      symm := ⟨fun {_ _} h => h.symm⟩
      loopless := ⟨fun _ h => h.choose.ne rfl⟩ }
  face x y z := ∃ t : X.face x.val y.val z.val, X.cone (X.ordered t) = C
  rotate := by
    rintro x y z ⟨t, ht⟩
    exact ⟨X.rotate t, (X.cone_rotate (X.ordered t)).trans ht⟩
  swap := by
    rintro x y z ⟨t, ht⟩
    exact ⟨X.swap t, (X.cone_swap (X.ordered t)).trans ht⟩
  side := by
    rintro x y z ⟨t, ht⟩
    exact ⟨X.side t, X.ordered t, ht, Or.inl rfl⟩

private theorem exists_edge_values (C : X.ConeBlock) (w : Cochain (X.ConeVertex C)) :
    ∀ e : X.SideEdge, ∃ f : V → ZMod 2,
      ∀ x y (adj : X.graph.Adj x y) (inc : X.ConeIncident C (X.sideEdge adj)), X.sideEdge adj = e →
        f x + f y = w.value ⟨x, y, adj, inc⟩ ⟨y, x, (show X.InCone C x y from ⟨adj, inc⟩).symm⟩ := by
  classical
  intro e
  by_cases inc : X.ConeIncident C e
  · obtain ⟨u, v, uv, rfl⟩ := X.sideEdge_rep e
    let target := w.value ⟨u, v, uv, inc⟩ ⟨v, u, (show X.InCone C u v from ⟨uv, inc⟩).symm⟩
    refine ⟨fun x => if x = u then target else 0, fun x y adj hit same => ?_⟩
    have sides := congrArg Subtype.val same
    rcases Sym2.eq_iff.mp sides with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [target, uv.ne.symm]
    · rw [w.symm]
      simp [target, uv.ne.symm]
  · exact ⟨fun _ => 0, fun _ _ _ hit eq => (inc (eq ▸ hit)).elim⟩

/-- Extend a cochain on a cone piece by choosing a potential for each
retracted edge. On every outside face the same potential is used for all
three sides, so the extended cochain is closed. -/
theorem conePiece_exact (exactness : X.Exact) (C : X.ConeBlock) : (X.conePiece C).Exact := by
  classical
  intro w closed
  obtain ⟨r, fixes, constant⟩ := X.exists_edge_retraction exactness C
  choose f agree using X.exists_edge_values C w
  let u (x y : V) := if adj : X.graph.Adj x y then
    f (r (X.sideEdge adj)) x + f (r (X.sideEdge adj)) y else 0
  let lifted : Cochain V :=
    { value := u
      symm := fun x y => by
        by_cases h : X.graph.Adj x y
        · simp [u, h, h.symm, X.sideEdge_symm h, add_comm]
        · simp [u, h, show ¬ X.graph.Adj y x from fun hey => h hey.symm]
      diag := fun x => by simp [u] }
  have values {x y : V} (adj : X.graph.Adj x y) (inc : X.ConeIncident C (X.sideEdge adj)) :
      lifted.value x y = w.value ⟨x, y, adj, inc⟩ ⟨y, x, (show X.InCone C x y from ⟨adj, inc⟩).symm⟩ := by
    simp only [lifted, u, dite_eq_left adj, fixes (X.sideEdge adj) inc]
    exact agree _ x y adj inc rfl
  have closes : X.Closed lifted := by
    intro x y z tri
    let t := X.ordered tri
    let xy := X.side tri
    let yz := X.side (X.rotate tri)
    let xz := (X.side (X.rotate (X.rotate tri))).symm
    by_cases inside : X.cone t = C
    · have e : X.ConeIncident C (X.sideEdge xy) := ⟨t, inside, Or.inl rfl⟩
      have f : X.ConeIncident C (X.sideEdge yz) := ⟨t, inside, Or.inr (Or.inl rfl)⟩
      have g : X.ConeIncident C (X.sideEdge xz) := ⟨t, inside, Or.inr (Or.inr Sym2.eq_swap)⟩
      rw [values xy e, values yz f, values xz g]
      exact closed ⟨tri, inside⟩
    · have sides : r (X.sideEdge yz) = r (X.sideEdge xy) :=
        constant t inside _ _ (Or.inr (Or.inl rfl)) (Or.inl rfl)
      have last : r (X.sideEdge xz) = r (X.sideEdge xy) :=
        constant t inside _ _ (Or.inr (Or.inr Sym2.eq_swap)) (Or.inl rfl)
      simp only [lifted, u, dite_eq_left xy, dite_eq_left yz, dite_eq_left xz, sides, last,
        ← add_assoc, add_assoc (f (r (X.sideEdge xy)) x), add_self_modTwo, add_zero]
  obtain ⟨k, equations⟩ := exactness lifted closes
  refine ⟨fun x => k x.val, ?_⟩
  rintro x y ⟨adj, inc⟩
  exact (equations adj).trans (values adj inc)

end WellNestedWordProblem.FiniteCyclicHierarchy.Complex

#print axioms WellNestedWordProblem.FiniteCyclicHierarchy.Complex.coneGraph_tree
#print axioms WellNestedWordProblem.FiniteCyclicHierarchy.Complex.conePiece_exact
