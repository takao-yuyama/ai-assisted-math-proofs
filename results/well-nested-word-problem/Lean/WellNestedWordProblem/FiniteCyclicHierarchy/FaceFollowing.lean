import WellNestedWordProblem.FiniteCyclicHierarchy.ConeCycles
import WellNestedWordProblem.FiniteCyclicHierarchy.StableLive

/-! Nonbacktracking succession of faces round a common vertex. -/

namespace WellNestedWordProblem.FiniteCyclicHierarchy.Complex

open SimpleGraph WellNestedWordProblem.FiniteCyclicHierarchy.StablePairs
variable {V : Type} (X : Complex V)

def FollowsFace (p q : X.OrderedFace) : Prop :=
  p.val.1 = q.val.1 ∧ p.val.2.2 = q.val.2.1 ∧ p.val.2.1 ≠ q.val.2.2

variable {X} {W : Finset X.OrderedFace}

theorem centers_eq_of_minimal (h : MinimalLive X.FollowsFace W)
    {f g : X.OrderedFace} (hf : f ∈ W) (hg : g ∈ W) : f.val.1 = g.val.1 := by
  refine h.propagate (fun t => f.val.1 = t.val.1) ⟨f, hf, rfl⟩ ?_ g hg
  intro a ha ca
  obtain ⟨b, hb, ab⟩ := h.live.2 a ha
  exact ⟨b, hb, ab, ca.trans ab.1⟩

private theorem rims_distinct (f : X.OrderedFace) : f.val.2.1 ≠ f.val.2.2 :=
  (X.side (X.rotate f.property)).ne

theorem rim_source_injective (h : MinimalLive X.FollowsFace W) {f g : X.OrderedFace}
    (hf : f ∈ W) (hg : g ∈ W) (same : f.val.2.1 = g.val.2.1) : f = g :=
  h.source_injective (fun t => t.val.2.1) (fun t => t.val.2.2)
    (fun a _ => rims_distinct a)
    (fun a ha b hb => ⟨fun ab => ab.2, fun ab => ⟨centers_eq_of_minimal h ha hb, ab⟩⟩) f hf g hg same

theorem no_rim_reverse (h : MinimalLive X.FollowsFace W) {f g : X.OrderedFace}
    (hf : f ∈ W) (hg : g ∈ W) (same : f.val.2.2 = g.val.2.1) : f.val.2.1 ≠ g.val.2.2 :=
  h.no_reverse (fun t => t.val.2.1) (fun t => t.val.2.2)
    (fun a _ => rims_distinct a)
    (fun a ha b hb => ⟨fun ab => ab.2, fun ab => ⟨centers_eq_of_minimal h ha hb, ab⟩⟩) hf hg same

theorem cone_eq_of_adjacent_in_minimal (h : MinimalLive X.FollowsFace W)
    {f g : X.OrderedFace} (hf : f ∈ W) (hg : g ∈ W) (step : X.FollowsFace f g) :
    X.cone f = X.cone g := by
  let c := f.val.1
  let b := g.val.2.1
  let z := g.val.2.2
  let within (t : X.OrderedFace) := t.val.2.1 ≠ b → (X.linkAway c b).Reachable z t.val.2.1
  have all : ∀ t ∈ W, within t := by
    refine h.propagate within ⟨g, hg, fun neq => (neq rfl).elim⟩ ?_
    intro t ht atT
    obtain ⟨u, hu, tu⟩ := h.live.2 t ht
    refine ⟨u, hu, tu, fun atU => ?_⟩
    by_cases atB : t.val.2.1 = b
    · have same := rim_source_injective h ht hg atB
      have current : z = u.val.2.1 := by
        change g.val.2.2 = u.val.2.1
        rw [← same]
        exact tu.2.1
      exact current ▸ Reachable.rfl
    · have tri : X.face c t.val.2.1 u.val.2.1 := by
        change X.face f.val.1 t.val.2.1 u.val.2.1
        rw [centers_eq_of_minimal h hf ht, ← tu.2.1]
        exact t.property
      have link : (X.linkAway c b).Adj t.val.2.1 u.val.2.1 := ⟨atB, atU, tri⟩
      exact (atT atB).trans link.reachable
  have back : (X.linkAway c b).Reachable f.val.2.1 z :=
    (all f hf (fun eq => rims_distinct f (eq.trans step.2.1.symm))).symm
  have first : X.face c b f.val.2.1 := by
    change X.face f.val.1 g.val.2.1 f.val.2.1
    rw [← step.2.1]
    exact (X.swapLastFace f).property
  have second : X.face c b z := by
    change X.face f.val.1 g.val.2.1 g.val.2.2
    rw [step.1]
    exact g.property
  have e := X.cone_of_linkAway first second back
  have fe : X.ordered first = X.swapLastFace f :=
    Subtype.ext (Prod.ext rfl (Prod.ext step.2.1.symm rfl))
  have ge : X.ordered second = g := Subtype.ext (Prod.ext step.1 rfl)
  rw [fe, ge] at e
  exact (X.cone_swapLast f).symm.trans e

theorem cone_eq_of_minimal (h : MinimalLive X.FollowsFace W)
    {f g : X.OrderedFace} (hf : f ∈ W) (hg : g ∈ W) : X.cone f = X.cone g := by
  refine h.propagate (fun t => X.cone f = X.cone t) ⟨f, hf, rfl⟩ ?_ g hg
  intro p hp same
  obtain ⟨q, hq, step⟩ := h.live.2 p hp
  exact ⟨q, hq, step, same.trans (cone_eq_of_adjacent_in_minimal h hp hq step)⟩

end WellNestedWordProblem.FiniteCyclicHierarchy.Complex

#print axioms WellNestedWordProblem.FiniteCyclicHierarchy.Complex.cone_eq_of_minimal
