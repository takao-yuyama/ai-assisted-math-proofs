import WellNestedWordProblem.MalnormalSpecialQuotients.EllipticSplitting

/-! For a tree with one unoriented edge orbit, almost malnormality
of an edge stabilizer gives the incident-family condition. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling

variable {G V : Type} [Group G] [MulAction G V] {X : SimpleGraph V}

abbrev edgeGroup (G : Type) [Group G] [MulAction G V] (u v : V) : Subgroup G :=
  MulAction.stabilizer G u ⊓ MulAction.stabilizer G v

theorem edge_group_translate (g : G) (u v : V) :
    edgeGroup G (g • u) (g • v) = (edgeGroup G u v).map (MulAut.conj g).toMonoidHom := by
  simp only [edgeGroup,MulAction.stabilizer_smul_eq_stabilizer_map_conj,
    Subgroup.map_inf _ _ (MulAut.conj g).toMonoidHom (MulAut.conj g).injective]

theorem infinite_intersection_same_unoriented_edge {u v x y : V}
    (apart : ∀ g : G, Infinite (edgeGroup G u v ⊓
      (edgeGroup G u v).map (MulAut.conj g).toMonoidHom : Subgroup G) → g ∈ edgeGroup G u v)
    (orbit : Cross G u v x y) (large : Infinite (edgeGroup G u v ⊓ edgeGroup G x y : Subgroup G)) :
    (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
  obtain ⟨g,forward | reverse⟩ := orbit
  · obtain ⟨rfl,rfl⟩ := forward
    rw [edge_group_translate] at large
    exact .inl (apart g large)
  · obtain ⟨rfl,rfl⟩ := reverse
    have same : edgeGroup G (g • v) (g • u) =
        (edgeGroup G u v).map (MulAut.conj g).toMonoidHom :=
      (inf_comm ..).trans (edge_group_translate g u v)
    rw [same] at large
    obtain ⟨left,right⟩ := apart g large
    exact .inr ⟨right,left⟩

theorem single_edge_orbit_finite_intersections {u v x y : V}
    (apart : ∀ g : G, Infinite (edgeGroup G u v ⊓
      (edgeGroup G u v).map (MulAut.conj g).toMonoidHom : Subgroup G) → g ∈ edgeGroup G u v)
    (orbit : Cross G u v x y)
    (different : ¬ ((x = u ∧ y = v) ∨ (x = v ∧ y = u))) :
    Finite (edgeGroup G u v ⊓ edgeGroup G x y : Subgroup G) :=
  not_infinite_iff_finite.mp fun large => different
    (infinite_intersection_same_unoriented_edge apart orbit large)

private theorem adjacent_translate (move : ∀ g : G, ∀ {u v}, X.Adj u v → X.Adj (g • u) (g • v))
    {u v : V} (g : G) (fix : g ∈ MulAction.stabilizer G u) (edge : X.Adj u v) :
    X.Adj u (g • v) := by
  have eq : g • u = u := fix
  simpa only [eq] using move g edge

theorem single_edge_orbit_incident_family
    (move : ∀ g : G, ∀ {u v}, X.Adj u v → X.Adj (g • u) (g • v))
    (one_orbit : ∀ u v x y, X.Adj u v → X.Adj x y → Cross G u v x y)
    (apart : ∀ u v, X.Adj u v → ∀ g : G, Infinite (edgeGroup G u v ⊓
      (edgeGroup G u v).map (MulAut.conj g).toMonoidHom : Subgroup G) → g ∈ edgeGroup G u v)
    {I : Type} (u : V) (next : I → V) (edge : ∀ i, X.Adj u (next i))
    (separate : ∀ i j (g : MulAction.stabilizer G u), g.val • next j = next i → i = j) :
    let H (i : I) := (edgeGroup G u (next i)).subgroupOf (MulAction.stabilizer G u)
    ∀ i j (g : MulAction.stabilizer G u),
      Infinite (H i ⊓ (H j).map (MulAut.conj g).toMonoidHom : Subgroup (MulAction.stabilizer G u)) →
      i = j ∧ g ∈ H i := by
  intro H i j g big
  let A := edgeGroup G u (next i)
  let B := edgeGroup G u (g.val • next j)
  have fix : g.val • u = u := g.property
  have read : (edgeGroup G u (next j)).map (MulAut.conj g.val).toMonoidHom = B :=
    (edge_group_translate g.val u (next j)).symm.trans
      (congrArg (fun z => edgeGroup G z (g.val • next j)) fix)
  let f (x : (H i ⊓ (H j).map (MulAut.conj g).toMonoidHom : Subgroup (MulAction.stabilizer G u))) :
      (A ⊓ B : Subgroup G) :=
    ⟨x.val.val,x.property.1,by
      rw [←read]
      obtain ⟨y,hy,eq⟩ := x.property.2
      exact ⟨y.val,hy,congrArg Subtype.val eq⟩⟩
  have inj : Function.Injective f := fun x y eq =>
    Subtype.ext (Subtype.ext (congrArg (fun z : (A ⊓ B : Subgroup G) => z.val) eq))
  have after := adjacent_translate move g.val g.property (edge j)
  have same := infinite_intersection_same_unoriented_edge (apart u (next i) (edge i))
    (one_orbit u (next i) u (g.val • next j) (edge i) after) (Infinite.of_injective f inj)
  have moved : g.val • next j = next i :=
    same.elim And.right (fun h => ((edge i).ne h.1).elim)
  have sameIndex := separate i j g moved
  subst j
  exact ⟨rfl,fix,moved⟩

end WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling.single_edge_orbit_finite_intersections
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling.single_edge_orbit_incident_family
