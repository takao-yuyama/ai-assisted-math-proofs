import WellNestedWordProblem.RelativeSurfaceMaps.ActualRefinement

namespace WellNestedWordProblem.RelativeSurfaceMaps.InducedTrees
open MullerSchupp.GroupTree WNPlane WellNestedWordProblem.BassSerre WNPlane.FreeFactors WellNestedWordProblem.RelativeSurfaceMaps.LocalReplacement
attribute [local instance] WNPlane.projectInstance

variable {G V : Type} [Group G] {t : Rooted V} {a : Action G V t} (d : Domain a)
variable (W : Orbit a → Type) (s : ∀ q, Rooted (W q))
variable (b : ∀ q, Action (Fix a (d.point q)) (W q) (s q))

theorem fixes_dart_iff (g : G) (e : Edge t) :
    a.onEdge g e = e ↔ g ∈ Rim (a := a) e :=
  ⟨fun h => ⟨congrArg Edge.src h, congrArg Edge.dst h⟩, fun h => Edge.ext h.1 h.2⟩

/-- It suffices to make each incident edge group elliptic in the
local action, after transport to the chosen vertex representative. -/
theorem attachment_of_relative
    (relative : ∀ e : Edge t, ∃ u : W (orbitOf a e.src),
      ∀ g : Rim (a := a) e, (b (orbitOf a e.src)).act (leftRim d e g) u = u) :
    Nonempty (Attachment d W s b) := by
  apply exists_attachment
  intro e
  obtain ⟨u, h⟩ := relative e
  refine ⟨u, fun g fix => ?_⟩
  let k : Rim (a := a) e := ⟨g, (fixes_dart_iff g e).mp fix⟩
  have same : localElement d W g ⟨e.src, orbitOf a e.src, u, rfl⟩ = leftRim d e k := by
    apply Subtype.ext
    change defect d g e.src = (coord d e.src)⁻¹ * g * coord d e.src
    rw [defect, show a.act g e.src = e.src from k.property.1]
  rw [same]
  exact h k

noncomputable def place (v : V) (u : W (orbitOf a v)) : Bundle W := ⟨v, (chart W v).symm u⟩

theorem place_injective (v : V) : Function.Injective (place W v) := by
  intro u u' h
  apply (chart W v).symm.injective
  exact eq_of_heq (Sigma.mk.inj h).2

theorem place_surjective (v : V) (x : Bundle W) (hx : x.1 = v) : ∃ u, place W v u = x := by
  rcases x with ⟨y,z⟩
  change y=v at hx
  subst y
  exact ⟨chart W v z, congrArg (Sigma.mk v) ((chart W v).symm_apply_apply z)⟩

variable (P : Attachment d W s b)
theorem action_on_fiber (v : V) (u : W (orbitOf a v)) (g : Fix a v) :
    (refinedAction d W s b P).act (g : G) (place W v u) =
      place W v ((b (orbitOf a v)).act (toHome d v g) u) := by
  let rep (z : W (orbitOf a v)) : Point W := ⟨v, orbitOf a v, z, rfl⟩
  change toBundle W (move d W s b (g : G) (rep u)) =
    toBundle W (rep ((b (orbitOf a v)).act (toHome d v g) u))
  apply congrArg (toBundle W)
  refine point_ext W (x := move d W s b (g : G) (rep u))
    (y := rep ((b (orbitOf a v)).act (toHome d v g) u)) g.property rfl ?_
  have eq : localElement d W (g : G) (rep u) = toHome d v g := by
    apply Subtype.ext
    change defect d (g : G) v = (coord d v)⁻¹ * g.val * coord d v
    rw [defect, show a.act (g : G) v = v from g.property]
  exact heq_of_eq (congrArg (fun h => (b (orbitOf a v)).act h u) eq)

theorem on_collapse (H : Subgroup G) :
    Refinement.Elliptic (refinedAction d W s b P) H → Refinement.Elliptic a H := by
  rintro ⟨x, hx⟩
  refine ⟨x.1, ?_⟩
  intro g gH
  exact (refined_collapse d W s b P g x).symm.trans (congrArg Sigma.fst (hx gH))

theorem strict_of_local (v : V) (noPoint : ¬ ∃ u : W (orbitOf a v),
    ∀ h : Fix a v, (b (orbitOf a v)).act (toHome d v h) u = u) :
    Refinement.Elliptic a (Fix a v) ∧ ¬ Refinement.Elliptic (refinedAction d W s b P) (Fix a v) := by
  have moves : ∀ u : Fiber W v, ¬ Fix a v ≤ Fix (refinedAction d W s b P) ⟨v,u⟩ := by
    intro u fixed
    obtain ⟨z, at_⟩ := place_surjective W v (⟨v,u⟩ : Bundle W) rfl
    apply noPoint
    refine ⟨z, fun h => place_injective W v ?_⟩
    exact (action_on_fiber d W s b P v z h).symm.trans (at_.symm ▸ fixed h.property)
  exact (TreeOfTrees.strict_at a (refinedAction d W s b P) (refined_collapse d W s b P) v moves).2

#print axioms attachment_of_relative
#print axioms strict_of_local
end WellNestedWordProblem.RelativeSurfaceMaps.InducedTrees
