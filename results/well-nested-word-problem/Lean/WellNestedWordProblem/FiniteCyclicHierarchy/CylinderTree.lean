import WellNestedWordProblem.FiniteCyclicHierarchy.Directions
import WellNestedWordProblem.FiniteCyclicHierarchy.SeedTree
import WNBassCylinderAction

/-! Use the cyclic directions of the group to turn an infinite cyclic
splitting into a tree of cylinders. Away from the cylinder centers,
distinct incident directions have trivial common stabilizer. -/

namespace WellNestedWordProblem.FiniteCyclicHierarchy

open MullerSchupp.GroupTree MullerSchupp.GroupTreeSubdivision WNPlane.FreeFactors
attribute [local instance] WNPlane.projectInstance

structure ResolutionTree (G : Type) [Group G] where
  V : Type
  tree : Rooted V
  action : Action G V tree
  noInversion : NoInversion action
  unfixed : ¬ ∃ v, ∀ g, action.act g v = v
  special : V → Prop
  special_preserved : ∀ g v, special v → special (action.act g v)
  special_cyclic : ∀ v, special v → IsCyclic (Fix action v)
  special_independent : ∀ x y, tree.Adj x y → special x → ¬ special y
  edge_cyclic : ∀ x y, tree.Adj x y → IsCyclic (Fix action x ⊓ Fix action y : Subgroup G)
  ordinary_edge_free : ∀ x y, tree.Adj x y → ¬ special x → ¬ special y →
    ∀ g, action.act g x = x → action.act g y = y → g = 1
  ordinary_turn_free : ∀ x y z, tree.Adj x y → tree.Adj x z → ¬ special x → y ≠ z →
    ∀ g, action.act g x = x → action.act g y = y → action.act g z = z → g = 1

section Cylinders

open WellNestedWordProblem.BassSerre.Cylinders
variable {G V : Type} [Group G] {t : Rooted V}
variable (a : Action G V t) (D : CyclicDirections G)
variable (edges : ∀ x y, t.Adj x y → Nonempty (Multiplicative ℤ ≃* (Fix a x ⊓ Fix a y : Subgroup G)))

local instance instMulActionPoints_wNCyclicHierarchyCylinderTree : MulAction G D.Points := D.action

private abbrev rim (e : Upper t) : Subgroup G := Fix a e.val ⊓ Fix a (t.parent e.val)

include edges in
private theorem live (e : Upper t) : ∃ g : G, g ≠ 1 ∧ g ∈ rim a e := by
  obtain ⟨iso⟩ := edges e.val (t.parent e.val) (Or.inl ⟨e.property, rfl⟩)
  let s : rim a e := iso (Multiplicative.ofAdd (1 : ℤ))
  refine ⟨s.val, fun eq => ?_, s.property⟩
  have trivial : s = 1 := Subtype.ext eq
  exact (by decide : Multiplicative.ofAdd (1 : ℤ) ≠ 1)
    (iso.injective (trivial.trans iso.map_one.symm))

private noncomputable def label (e : Upper t) : D.Points :=
  (D.unique (live a edges e).choose (live a edges e).choose_spec.1).exists.choose

private theorem chosen_fixes_direction (e : Upper t) :
    (live a edges e).choose • label a D edges e = label a D edges e :=
  (D.unique (live a edges e).choose (live a edges e).choose_spec.1).exists.choose_spec

private theorem rim_fixes_direction (e : Upper t) {g : G} (inside : g ∈ rim a e) :
    g • label a D edges e = label a D edges e := by
  obtain ⟨iso⟩ := edges e.val (t.parent e.val) (Or.inl ⟨e.property, rfl⟩)
  let _ : IsCyclic (rim a e) := isCyclic_of_surjective iso.toMonoidHom iso.surjective
  let _ : CommGroup (rim a e) := IsCyclic.commGroup
  let b : rim a e := ⟨(live a edges e).choose, (live a edges e).choose_spec.2⟩
  have commute : Commute g (live a edges e).choose :=
    congrArg Subtype.val (mul_comm (⟨g, inside⟩ : rim a e) b)
  exact D.fixes_of_commute (live a edges e).choose_spec.1 (chosen_fixes_direction a D edges e) commute

private theorem conjugate_mem_rim (h : G) (e : Upper t) {g : G} (inside : g ∈ rim a e) :
    h * g * h⁻¹ ∈ rim a (moveEdge a h e) := by
  have moved (x : V) (fixed : a.act g x = x) :
      a.act (h * g * h⁻¹) (a.act h x) = a.act h x := by
    have undo : a.act h⁻¹ (a.act h x) = x := by
      rw [← a.mul]
      change a.act (h⁻¹ * h) x = x
      rw [inv_mul_cancel]
      exact a.unit x
    calc
      a.act (h * g * h⁻¹) (a.act h x) = a.act (h * g) (a.act h⁻¹ (a.act h x)) := a.mul _ _ _
      _ = a.act (h * g) x := congrArg (a.act (h * g)) undo
      _ = a.act h (a.act g x) := a.mul _ _ _
      _ = a.act h x := congrArg (a.act h) fixed
  have first := moved e.val inside.1
  have second := moved (t.parent e.val) inside.2
  obtain ⟨hs, ht⟩ | ⟨hs, ht⟩ := moveEdge_spec a h e
  · change a.act (h * g * h⁻¹) (moveEdge a h e).val = (moveEdge a h e).val ∧
      a.act (h * g * h⁻¹) (t.parent (moveEdge a h e).val) = t.parent (moveEdge a h e).val
    rw [ht, hs]
    exact ⟨first, second⟩
  · change a.act (h * g * h⁻¹) (moveEdge a h e).val = (moveEdge a h e).val ∧
      a.act (h * g * h⁻¹) (t.parent (moveEdge a h e).val) = t.parent (moveEdge a h e).val
    rw [ht, hs]
    exact ⟨second, first⟩

private theorem label_equivariant (h : G) (e : Upper t) :
    label a D edges (moveEdge a h e) = h • label a D edges e := by
  let g := (live a edges e).choose
  have moved : h * g * h⁻¹ ∈ rim a (moveEdge a h e) :=
    conjugate_mem_rim a h e (live a edges e).choose_spec.2
  have ne : h * g * h⁻¹ ≠ 1 := by
    have gn : g ≠ 1 := (live a edges e).choose_spec.1
    intro eq
    apply gn
    have same := congrArg (fun x : G => h⁻¹ * x * h) eq
    simpa [mul_assoc] using same
  have fixes : (h * g * h⁻¹) • (h • label a D edges e) = h • label a D edges e := by
    rw [← mul_smul, inv_mul_cancel_right, mul_smul]
    exact congrArg (h • ·) (chosen_fixes_direction a D edges e)
  exact (D.unique _ ne).unique (rim_fixes_direction a D edges _ moved) fixes

private theorem labels_preserved : Preserved a (label a D edges) := by
  intro g e f he
  rw [label_equivariant, label_equivariant, he]

local notation "K" => label a D edges
local notation "A" => action a K (labels_preserved a D edges)

private theorem center_direction_fixed {c : Center t K} {g : G}
    (fixed : (A).act g (.inr c) = .inr c) : g • c.val.2 = c.val.2 := by
  obtain ⟨e, he⟩ := c.property
  have co : cylinder t K e = c := Subtype.ext he
  subst c
  change Sum.inr (moveCenter a K g (cylinder t K e)) = Sum.inr (cylinder t K e) at fixed
  rw [moves_cylinder a K (labels_preserved a D edges)] at fixed
  have same := congrArg (fun S : Center t K => S.val.2) (Sum.inr.inj fixed)
  exact (label_equivariant a D edges g e).symm.trans same

private theorem center_is_cyclic (c : Center t K) : IsCyclic (Fix A (.inr c)) := by
  let _ := D.cyclic c.val.2
  let le : Fix A (.inr c) ≤ MulAction.stabilizer G c.val.2 := fun _ h =>
    center_direction_fixed a D edges h
  exact isCyclic_of_injective (Subgroup.inclusion le) (Subgroup.inclusion_injective le)

private theorem centers_at_point_agree {v : V} {c d : Center t K}
    (atC : Touches t K v c) (atD : Touches t K v d) (same : c.val.2 = d.val.2) : c = d := by
  obtain ⟨u, rfl, hitU⟩ := atC
  obtain ⟨w, rfl, hitW⟩ := atD
  exact same_at t K u w hitU hitW same

private noncomputable def cylinderResolutionTree (unfixed : ¬ ∃ v, ∀ g, a.act g v = v)
    (noncyclic : ¬ IsCyclic G) : ResolutionTree G where
  V := Node t K
  tree := tree t K
  action := A
  noInversion := no_flip a K (labels_preserved a D edges)
  unfixed := by
    rintro ⟨v|c, all⟩
    · exact unfixed ⟨v, fun g => Sum.inl.inj (all g)⟩
    · let _ := center_is_cyclic a D edges c
      exact noncyclic (isCyclic_of_surjective (Fix A (.inr c)).subtype (fun g => ⟨⟨g, all g⟩, rfl⟩))
  special := fun v => ∃ c, v = Sum.inr c
  special_preserved := by rintro g _ ⟨c, rfl⟩; exact ⟨moveCenter a K g c, rfl⟩
  special_cyclic := by rintro _ ⟨c, rfl⟩; exact center_is_cyclic a D edges c
  special_independent := by
    rintro x y adj ⟨c, rfl⟩ ⟨d, rfl⟩
    rcases bipartite t K adj with ⟨v, c, h, _⟩ | ⟨v, d, _, h⟩ <;> cases h
  edge_cyclic := by
    intro x y adj
    rcases bipartite t K adj with ⟨v, c, rfl, rfl⟩ | ⟨v, c, rfl, rfl⟩
    · let _ := center_is_cyclic a D edges c
      exact Subgroup.isCyclic_of_le inf_le_right
    · let _ := center_is_cyclic a D edges c
      exact Subgroup.isCyclic_of_le inf_le_left
  ordinary_edge_free := by
    intro x y adj first second
    rcases bipartite t K adj with ⟨v, c, rfl, rfl⟩ | ⟨v, c, rfl, rfl⟩
    · exact (second ⟨c, rfl⟩).elim
    · exact (first ⟨c, rfl⟩).elim
  ordinary_turn_free := by
    intro x y z e f hx ne g _ gy gz
    rcases bipartite t K e with ⟨v, c, rfl, rfl⟩ | ⟨v, c, rfl, rfl⟩
    · rcases bipartite t K f with ⟨w, d, _, rfl⟩ | ⟨w, d, clash, _⟩
      · by_contra ng
        have same := (D.unique g ng).unique
          (center_direction_fixed a D edges gy) (center_direction_fixed a D edges gz)
        exact ne (congrArg Sum.inr (centers_at_point_agree a D edges ((mixed t K ..).mp e)
          ((mixed t K ..).mp f) same))
      · cases clash
    · exact (hx ⟨c, rfl⟩).elim

end Cylinders

variable {G : Type} [Group G]

/-- Every counterexample has a resolution tree with free turns away from
the vertices whose stabilizers are already cyclic. -/
theorem resolutionTree_of_no_hierarchy (directions : CyclicDirections G)
    (tf : ∀ g : G, IsOfFinOrder g → g = 1)
    (bad : ¬ ∃ h, WellNestedWordProblem.FiniteCyclicHierarchy G h) : Nonempty (ResolutionTree G) := by
  obtain ⟨seed⟩ := seed_of_no_hierarchy bad
  rcases seed.edges with trivial | infinite
  · have free {x y : seed.V} (adj : seed.tree.Adj x y) (g : G)
        (hx : seed.action.act g x = x) (hy : seed.action.act g y = y) : g = 1 := by
      let _ := trivial x y adj
      exact congrArg Subtype.val
        (Subsingleton.elim (⟨g, hx, hy⟩ : (Fix seed.action x ⊓ Fix seed.action y : Subgroup G)) 1)
    refine ⟨⟨seed.V, seed.tree, seed.action, seed.noInversion, seed.unfixed, fun _ => False,
      fun _ _ h => h, fun _ h => h.elim, fun _ _ _ h => h.elim, ?_,
      fun _ _ adj _ _ => free adj, fun _ _ _ adj _ _ _ g hx hy _ => free adj g hx hy⟩⟩
    intro x y adj
    let _ := trivial x y adj
    infer_instance
  · exact ⟨cylinderResolutionTree seed.action directions infinite seed.unfixed
      (fun cyclic => bad ⟨0, hierarchy_of_cyclic tf cyclic⟩)⟩

end WellNestedWordProblem.FiniteCyclicHierarchy

#print axioms WellNestedWordProblem.FiniteCyclicHierarchy.resolutionTree_of_no_hierarchy
