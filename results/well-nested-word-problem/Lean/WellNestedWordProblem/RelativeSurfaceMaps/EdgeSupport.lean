import WellNestedWordProblem.RelativeSurfaceMaps.ActualRefinement
import WellNestedWordProblem.RelativeSurfaceMaps.CyclicDirections
import WNBassCylinderDirections

namespace WellNestedWordProblem.RelativeSurfaceMaps.CyclicDirections
open MullerSchupp.GroupTree MullerSchupp.GroupTreeSubdivision WellNestedWordProblem.BassSerre WNPlane.FreeFactors
attribute [local instance] WNPlane.projectInstance

variable {G V U : Type} [Group G] {t : Rooted V} {s : Rooted U}
variable (a : Action G V t)

def edgeSupport : Set (Class G) :=
  {q | ∃ (e : Edge t) (g : G), g ≠ 1 ∧ g ∈ Rim (a := a) e ∧ direction g = q}

@[simp] theorem rim_rev (e : Edge t) : Rim (a := a) e.rev = Rim (a := a) e := inf_comm ..

theorem rim_move (k : G) (e : Edge t) :
    Rim (a := a) (a.onEdge k e) = (Rim (a := a) e).map (MulAut.conj k).toMonoidHom := by
  ext x
  constructor
  · rintro ⟨left, right⟩
    have undo (v : V) : a.act k⁻¹ (a.act k v) = v := by rw [←act_mul, inv_mul_cancel, act_one]
    have one := Cylinders.conjugate_fixes (a := a) k⁻¹ left
    have two := Cylinders.conjugate_fixes (a := a) k⁻¹ right
    change a.act _ (a.act k⁻¹ (a.act k e.src)) = a.act k⁻¹ (a.act k e.src) at one
    change a.act _ (a.act k⁻¹ (a.act k e.dst)) = a.act k⁻¹ (a.act k e.dst) at two
    simp only [undo] at one two
    refine ⟨(MulAut.conj k⁻¹) x, ⟨one, two⟩, ?_⟩
    change k * (k⁻¹ * x * (k⁻¹)⁻¹) * k⁻¹ = x
    group
  · rintro ⟨y, ⟨left, right⟩, rfl⟩
    exact ⟨Cylinders.conjugate_fixes (a := a) k left, Cylinders.conjugate_fixes (a := a) k right⟩

theorem rim_points (k : G) (forward : Bool) (e : Edge t) :
    Rim (a := a) (points (a := a) k forward e) =
      (Rim (a := a) e).map (MulAut.conj k).toMonoidHom := by
  cases forward <;> simp [points, rim_move]

theorem represented (d : Domain a) (e : Edge t) (x : G) (hx : x ≠ 1)
    (h : x ∈ Rim (a := a) e) :
    ∃ y : G, y ≠ 1 ∧ y ∈ Rim (a := a) (representative d (orbitEdge a e)) ∧
      direction y = direction x := by
  obtain ⟨⟨k, forward⟩, named⟩ := has_transport d e
  rw [←named, rim_points] at h
  obtain ⟨y, hy, rfl⟩ := h
  refine ⟨y, ?_, hy, (conjugate_direction k y).symm⟩
  rintro rfl
  exact hx (map_one _)

theorem monotone (b : Action G U s)
    (survives : ∀ e : Edge t, ∃ f : Edge s, Rim (a := a) e ≤ Rim (a := b) f) :
    edgeSupport a ⊆ edgeSupport b := by
  rintro q ⟨e, x, hx, fx, rfl⟩
  obtain ⟨f, h⟩ := survives e
  exact ⟨f, x, hx, h fx, rfl⟩

section Induced
open WellNestedWordProblem.RelativeSurfaceMaps.InducedTrees WellNestedWordProblem.RelativeSurfaceMaps.LocalReplacement
variable (d : Domain a) (W : Orbit a → Type) (localTree : ∀ q, Rooted (W q))
variable (localAction : ∀ q, Action (Fix a (d.point q)) (W q) (localTree q))
variable (P : Attachment d W localTree localAction)

/-- Every old geometric edge contributes the same direction after
the actual equivariant replacement, even if other new edges have
proper-power stabilizers. -/
theorem replacement_monotone :
    edgeSupport a ⊆ edgeSupport (refinedAction d W localTree localAction P) := by
  apply monotone
  intro e
  obtain ⟨j, h⟩ := endpoints t e.edge
  let src := attached (InducedTrees.Fiber W) P.pin (downward j)
  let dst := attached (InducedTrees.Fiber W) P.pin (downward j).rev
  have adj : (refinedTree d W localTree localAction P).Adj src dst := by
    apply (adjacency (InducedTrees.Fiber W) (InducedTrees.fiberGraph W localTree) (InducedTrees.fiber_tree W localTree)
      (localRoot W localTree) P.pin).mpr
    exact Or.inr ⟨downward j, rfl, rfl⟩
  have eq := preserves_old_edge d W localTree localAction P j
  refine ⟨⟨src, dst, adj⟩, ?_⟩
  change Rim (a := a) e ≤ Fix (refinedAction d W localTree localAction P) src ⊓
    Fix (refinedAction d W localTree localAction P) dst
  rw [←eq]
  rcases h with ⟨left, right⟩ | ⟨left, right⟩
  · change Fix a e.src ⊓ Fix a e.dst ≤ _
    rw [right, left]
  · change Fix a e.src ⊓ Fix a e.dst ≤ _
    rw [right, left, inf_comm]

end Induced
#print axioms represented
#print axioms replacement_monotone
end WellNestedWordProblem.RelativeSurfaceMaps.CyclicDirections
