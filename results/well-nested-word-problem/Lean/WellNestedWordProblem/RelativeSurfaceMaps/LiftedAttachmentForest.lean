import WellNestedWordProblem.RelativeSurfaceMaps.AttachmentForest

/-! Each original attachment is lifted to a matching. Projecting a
rooted component of the lifted attaching forest is injective on its
vertices. This prevents two copies of one base point being identified. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.AttachmentForest

variable {X V W : Type} {A : AttachmentForest X V} {d : ℕ}

/-- The endpoints supplied by the lifts of the two chosen marked
positions over an original attachment. -/
structure Lift (A : AttachmentForest X V) (W : Type) (d : ℕ) where
  vertexMap : W → V
  child : X → Fin d → W
  parent : X → Fin d → W
  child_projects : ∀ e i, vertexMap (child e i) = A.child e
  parent_projects : ∀ e i, vertexMap (parent e i) = A.parent e
  child_injective : ∀ e, Function.Injective (child e)
  parent_injective : ∀ e, Function.Injective (parent e)

namespace Lift

variable (L : Lift A W d)

def forest : AttachmentForest (X × Fin d) W where
  child e := L.child e.1 e.2
  parent e := L.parent e.1 e.2
  child_injective := by
    rintro ⟨x,i⟩ ⟨y,j⟩ eq
    have same := congrArg L.vertexMap eq
    have base : x = y := A.child_injective
      ((L.child_projects x i).symm.trans (same.trans (L.child_projects y j)))
    subst y
    exact congrArg (Prod.mk x) (L.child_injective x eq)
  height := A.height ∘ L.vertexMap
  descends e := by
    change A.height (L.vertexMap (L.parent e.1 e.2)) < A.height (L.vertexMap (L.child e.1 e.2))
    rw [L.parent_projects,L.child_projects]
    exact A.descends e.1

theorem forest_card [Finite W] :
    Nat.card (Quot L.forest.Rel) + Nat.card X * d = Nat.card W := by
  simpa only [Nat.card_prod,Nat.card_fin] using L.forest.card_quotient_add

private theorem child_of_same_terminal {u v : W} (site : L.vertexMap u = L.vertexMap v)
    (glued : L.forest.terminal u = L.forest.terminal v) (used : u ∈ Set.range L.forest.child) :
    v ∈ Set.range L.forest.child := by
  by_contra missed
  obtain ⟨e,rfl⟩ := used
  have less := L.forest.terminal_child_height e
  rw [glued, L.forest.terminal_root (⟨v,missed⟩ : L.forest.Root)] at less
  have equal : L.forest.height (L.forest.child e) = L.forest.height v := congrArg A.height site
  exact (Nat.lt_irrefl _) (less.trans_eq equal)

/-- Each lifted attaching component contains at most one point above
any vertex of the original attaching forest. -/
theorem eq_of_terminal_and_site (u v : W) (site : L.vertexMap u = L.vertexMap v)
    (glued : L.forest.terminal u = L.forest.terminal v) : u = v := by
  by_cases used : u ∈ Set.range L.forest.child
  · have used' := L.child_of_same_terminal site glued used
    obtain ⟨⟨e,i⟩,hu⟩ := used
    obtain ⟨⟨f,j⟩,hv⟩ := used'
    change L.child e i = u at hu
    change L.child f j = v at hv
    have childSite : L.vertexMap (L.child e i) = L.vertexMap (L.child f j) :=
      ((congrArg L.vertexMap hu).trans site).trans (congrArg L.vertexMap hv).symm
    have base : e = f := A.child_injective
      ((L.child_projects e i).symm.trans (childSite.trans (L.child_projects f j)))
    subst f
    have childGlued : L.forest.terminal (L.child e i) = L.forest.terminal (L.child e j) :=
      ((congrArg L.forest.terminal hu).trans glued).trans (congrArg L.forest.terminal hv).symm
    have parentSite := (L.parent_projects e i).trans (L.parent_projects e j).symm
    have parentGlued := ((L.forest.terminal_child (e,i)).symm.trans childGlued).trans
      (L.forest.terminal_child (e,j))
    have parentEq := eq_of_terminal_and_site (L.parent e i) (L.parent e j) parentSite parentGlued
    exact hu.symm.trans ((congrArg (L.child e) (L.parent_injective e parentEq)).trans hv)
  · have used' : v ∉ Set.range L.forest.child := fun h =>
      used (L.child_of_same_terminal site.symm glued.symm h)
    have same := ((L.forest.terminal_root (⟨u,used⟩ : L.forest.Root)).symm.trans glued).trans
      (L.forest.terminal_root (⟨v,used'⟩ : L.forest.Root))
    exact congrArg Subtype.val same
termination_by A.height (L.vertexMap u)
decreasing_by
  rw [← hu]
  rw [L.parent_projects,L.child_projects]
  exact A.descends e

end Lift
end WellNestedWordProblem.RelativeSurfaceMaps.AttachmentForest

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.AttachmentForest.Lift.forest_card
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.AttachmentForest.Lift.eq_of_terminal_and_site
