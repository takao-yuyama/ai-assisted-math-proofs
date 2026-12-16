import WellNestedWordProblem.RelativeSurfaceMaps.LocalEllipticity
import WNBassPrunedTerminal

namespace WellNestedWordProblem.RelativeSurfaceMaps.InducedTrees
open MullerSchupp.GroupTree WellNestedWordProblem.BassSerre WNPlane.FreeFactors WellNestedWordProblem.RelativeSurfaceMaps.LocalReplacement
attribute [local instance] WNPlane.projectInstance

variable {G V : Type} [Group G] {t : Rooted V} {a : Action G V t} (d : Domain a)
variable (W : Orbit a → Type) (s : ∀ q, Rooted (W q))
variable (b : ∀ q, Action (Fix a (d.point q)) (W q) (s q))
variable (P : Attachment d W s b)

theorem inside_adj (v : V) (u w : W (orbitOf a v)) (e : (s _).Adj u w) :
    (refinedTree d W s b P).Adj (place W v u) (place W v w) :=
  (adjacency (Fiber W) (fiberGraph W s) (fiber_tree W s) (localRoot W s) P.pin).mpr
    (Or.inl ⟨v, (chart W v).symm u, (chart W v).symm w,
      by change (s _).Adj ((chart W v) ((chart W v).symm u)) ((chart W v) ((chart W v).symm w))
         simpa only [Equiv.apply_symm_apply] using e, rfl, rfl⟩)

theorem bridge_adj (e : Edge t) :
    (refinedTree d W s b P).Adj (attached (Fiber W) P.pin e) (attached (Fiber W) P.pin e.rev) :=
  (adjacency (Fiber W) (fiberGraph W s) (fiber_tree W s) (localRoot W s) P.pin).mpr
    (Or.inr ⟨e,rfl,rfl⟩)

theorem refined_no_inversion (baseNo : NoInversion a) (localNo : ∀ q, NoInversion (b q)) :
    NoInversion (refinedAction d W s b P) := by
  intro g x y edge swap₁ swap₂
  rcases (adjacency (Fiber W) (fiberGraph W s) (fiber_tree W s) (localRoot W s) P.pin).mp edge with
    ⟨v, u, w, h, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
  · let hG : Fix a v := ⟨g, (refined_collapse d W s b P g _).symm.trans (congrArg Sigma.fst swap₁)⟩
    let k := toHome d v hG
    obtain ⟨u',rfl⟩ := (chart W v).symm.surjective u
    obtain ⟨w',rfl⟩ := (chart W v).symm.surjective w
    have ed : (s (orbitOf a v)).Adj u' w' := by
      change (s _).Adj ((chart W v) ((chart W v).symm u')) ((chart W v) ((chart W v).symm w')) at h
      simpa only [Equiv.apply_symm_apply] using h
    have moves (z : W (orbitOf a v)) := action_on_fiber d W s b P v z hG
    have first := place_injective W v ((moves u').symm.trans swap₁)
    have second := place_injective W v ((moves w').symm.trans swap₂)
    exact localNo _ k u' w' ed first second
  · have first : a.act g e.src = e.dst :=
      (refined_collapse d W s b P g _).symm.trans (congrArg Sigma.fst swap₁)
    have second : a.act g e.dst = e.src :=
      (refined_collapse d W s b P g _).symm.trans (congrArg Sigma.fst swap₂)
    exact baseNo g e.src e.dst e.edge first second

/-- A vertex of a leafless base tree can be replaced by either a
singleton or a leafless tree without introducing terminal vertices. -/
theorem refined_leafless (base : ∀ v, ¬ Pruning.Terminal t v)
    (local_ : ∀ q, Subsingleton (W q) ∨ ∀ w, ¬ Pruning.Terminal (s q) w) :
    ∀ x, ¬ Pruning.Terminal (refinedTree d W s b P) x := by
  rintro ⟨v, w⟩ dead
  rcases local_ (orbitOf a v) with single | non
  · obtain ⟨x,y,ne,ex,ey⟩ := Pruning.branch v (base v)
    let e : Edge t := ⟨v,x,ex⟩
    let f : Edge t := ⟨v,y,ey⟩
    have only (i : Edge t) (eq : i.src = v) :
        attached (Fiber W) P.pin i = (⟨v,w⟩ : Bundle W) := by
      obtain ⟨u,hu⟩ := place_surjective W v (attached (Fiber W) P.pin i) eq
      obtain ⟨z,hz⟩ := place_surjective W v (⟨v,w⟩ : Bundle W) rfl
      exact hu.symm.trans ((congrArg (place W v) (single.elim u z)).trans hz)
    have w₁ := bridge_adj d W s b P e
    have w₂ := bridge_adj d W s b P f
    rw [only e rfl] at w₁
    rw [only f rfl] at w₂
    exact ne (congrArg Sigma.fst (dead _ _ w₁ w₂))
  · obtain ⟨p, hp⟩ := place_surjective W v (⟨v,w⟩ : Bundle W) rfl
    obtain ⟨u,z,ne,hu,hz⟩ := Pruning.branch p (non p)
    have w₁ := inside_adj d W s b P v p u hu
    have w₂ := inside_adj d W s b P v p z hz
    rw [hp] at w₁ w₂
    exact ne (place_injective W v (dead _ _ w₁ w₂))

#print axioms refined_no_inversion
#print axioms refined_leafless
end WellNestedWordProblem.RelativeSurfaceMaps.InducedTrees
