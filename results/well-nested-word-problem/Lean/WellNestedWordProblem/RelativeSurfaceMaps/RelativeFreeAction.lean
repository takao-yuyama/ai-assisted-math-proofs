import WellNestedWordProblem.RelativeSurfaceMaps.BridgeContraction

namespace WellNestedWordProblem.RelativeSurfaceMaps.InducedTrees
open MullerSchupp.GroupTree WellNestedWordProblem.BassSerre WNPlane.FreeFactors WellNestedWordProblem.RelativeSurfaceMaps.TreeContraction
attribute [local instance] WNPlane.projectInstance

variable {G V : Type} [Group G] {t : Rooted V} {a : Action G V t} (d : Domain a)
variable (W : Orbit a → Type) (s : ∀ q, Rooted (W q))
variable (b : ∀ q, Action (Fix a (d.point q)) (W q) (s q))

/-- Local actions with trivial edge groups assemble to a global
nontrivial action with trivial edge groups. Each assigned marker and
incident edge group must have a fixed point at the corresponding
local vertex. -/
theorem relative_free_action
    (relative : ∀ e : Edge t, ∃ u : W (orbitOf a e.src),
      ∀ g : Rim (a := a) e, (b (orbitOf a e.src)).act (leftRim d e g) u = u)
    (baseNo : NoInversion a) (localNo : ∀ q, NoInversion (b q))
    (local_ : ∀ q (e : Edge (s q)), Subsingleton (Rim (a := b q) e))
    (marks : Set (Subgroup G))
    (placed : ∀ H ∈ marks, ∃ (v : V) (hv : H ≤ Fix a v) (u : W (orbitOf a v)),
      ∀ h : H, (b (orbitOf a v)).act (toHome d v (Subgroup.inclusion hv h)) u = u)
    (v : V) (split : ¬ ∃ u : W (orbitOf a v),
      ∀ h : Fix a v, (b (orbitOf a v)).act (toHome d v h) u = u) :
    ∃ (U : Type) (r : Rooted U) (A : Action G U r),
      NoInversion A ∧ (∀ e : Edge r, Subsingleton (Rim (a := A) e)) ∧
      (¬ Refinement.Elliptic A (Fix a v)) ∧
      ∀ H ∈ marks, Refinement.Elliptic A H := by
  obtain ⟨P⟩ := attachment_of_relative d W s b relative
  have fixed : ∀ H ∈ marks, Refinement.Elliptic (refinedAction d W s b P) H := by
    intro H hm
    obtain ⟨x,hx,u,hu⟩ := placed H hm
    refine ⟨place W x u,fun g hg => ?_⟩
    have one := action_on_fiber d W s b P x u (Subgroup.inclusion hx ⟨g,hg⟩)
    exact one.trans (congrArg (place W x) (hu ⟨g,hg⟩))
  obtain ⟨trivial,persist⟩ := bridge_contraction_free d W s b P local_ marks fixed
  refine ⟨_,_,contractedAction d W s b P,?_,trivial,
    bridge_contraction_strict d W s b P v split,persist⟩
  exact TreeContraction.no_inversion _ _ _ _ (refined_no_inversion d W s b P baseNo localNo)

#print axioms relative_free_action

private structure FreeTree (K : Type) [Group K] where
  V : Type
  tree : Rooted V
  act : Action K V tree
  no : NoInversion act
  free : ∀ e : Edge tree, Subsingleton (Rim (a := act) e)

private def pointTree (K : Type) [Group K] : FreeTree K where
  V := PUnit
  tree := {
    root := PUnit.unit
    parent := id
    height := fun _ => 0
    root_zero := rfl
    zero_root := fun v _ => Subsingleton.elim v PUnit.unit
    lower := fun v h => (h (Subsingleton.elim v PUnit.unit)).elim }
  act := {
    act := fun _ _ => PUnit.unit
    unit := fun v => Subsingleton.elim _ v
    mul := fun _ _ _ => rfl
    edge := by rintro _ x y (⟨h,_⟩ | ⟨h,_⟩) <;> exact (h (Subsingleton.elim _ _)).elim }
  no := by rintro _ x y (⟨h,_⟩ | ⟨h,_⟩) <;> exact (h (Subsingleton.elim _ _)).elim
  free := by rintro ⟨x,y,⟨h,_⟩ | ⟨h,_⟩⟩ <;> exact (h (Subsingleton.elim _ _)).elim

variable {d} in
/-- A free splitting at one orbit suffices. At the remaining vertex
orbits take the action on a point. The hypotheses name every
peripheral that has to remain elliptic in the selected local tree. -/
theorem one_vertex_free_split (v : V) {U : Type} {r : Rooted U}
    (c : Action (Fix a (d.point (orbitOf a v))) U r)
    (baseNo : NoInversion a) (localNo : NoInversion c)
    (free : ∀ e : Edge r, Subsingleton (Rim (a := c) e))
    (split : ¬ ∃ u, ∀ g : Fix a (d.point (orbitOf a v)), c.act g u = u)
    (ports : ∀ e : Edge t, ∀ h : orbitOf a e.src = orbitOf a v,
      ∃ u, ∀ g : Rim (a := a) e, c.act (cast (congrArg (fun q : Orbit a => (Fix a (d.point q) : Type)) h) (leftRim d e g)) u = u)
    (marks : Set (Subgroup G))
    (marked : ∀ H ∈ marks, ∃ (x : V) (hx : H ≤ Fix a x),
      ∀ h : orbitOf a x = orbitOf a v,
        ∃ u, ∀ g : H, c.act (cast (congrArg (fun q : Orbit a => (Fix a (d.point q) : Type)) h)
          (toHome d x (Subgroup.inclusion hx g))) u = u) :
    ∃ (Y : Type) (p : Rooted Y) (A : Action G Y p),
      NoInversion A ∧ (∀ e : Edge p, Subsingleton (Rim (a := A) e)) ∧
      (¬ Refinement.Elliptic A (Fix a v)) ∧
      ∀ H ∈ marks, Refinement.Elliptic A H := by
  classical
  let o := orbitOf a v
  let K (q : Orbit a) := Fix a (d.point q)
  let chosen : FreeTree (K o) := ⟨U,r,c,localNo,free⟩
  let localTrees (q : Orbit a) : FreeTree (K q) :=
    if h : q = o then h.symm ▸ chosen else pointTree (K q)
  have localHere : localTrees o = chosen := by simp only [localTrees,dite_eq_left (rfl : o = o)]
  have elliptic (q : Orbit a) {J : Type} (f : J → K q)
      (h : ∀ eq : q = o, ∃ u, ∀ j, c.act (cast (congrArg (fun w => (K w : Type)) eq) (f j)) u = u) :
      ∃ (u : (localTrees q).V), ∀ j, (localTrees q).act.act (f j) u = u := by
    by_cases eq : q = o
    · subst q
      rw [localHere]
      exact h rfl
    · have singleton : Subsingleton (localTrees q).V := by
        simp only [localTrees,dite_eq_right eq]
        exact inferInstanceAs (Subsingleton PUnit)
      exact ⟨(localTrees q).tree.root,fun _ => singleton.elim _ _⟩
  refine relative_free_action d (fun q => (localTrees q).V) (fun q => (localTrees q).tree)
    (fun q => (localTrees q).act) (fun e => elliptic _ (leftRim d e) (ports e))
    baseNo (fun q => (localTrees q).no) (fun q => (localTrees q).free) marks ?_ v ?_
  · intro H hH
    obtain ⟨x,hx,h⟩ := marked H hH
    obtain ⟨u,hu⟩ := elliptic _ ((toHome d x).comp (Subgroup.inclusion hx)) h
    exact ⟨x,hx,u,hu⟩
  · intro h
    apply split
    obtain ⟨u,hu⟩ : ∃ u, ∀ g : Fix a v, c.act (toHome d v g) u = u := by
      change ∃ u : (localTrees o).V, ∀ g : Fix a v,
        (localTrees o).act.act (toHome d v g) u = u at h
      rwa [localHere] at h
    refine ⟨u,fun g => ?_⟩
    obtain ⟨g',rfl⟩ := toHome_surjective d v g
    exact hu g'

#print axioms one_vertex_free_split
end WellNestedWordProblem.RelativeSurfaceMaps.InducedTrees
