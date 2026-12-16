import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotLiftedChamberPaths

/-! The uncut augmented complex has the same developed coordinates
as its black base. Both peripheral squares and their attaching
faces lift at exactly the original Artin displacement. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical CategoryTheory WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover
noncomputable section

variable {L V I : Type} {E : L → L → Prop} {X : Local E V}
variable (Z : I → Peripheral X) (o : Sheets X)

abbrev AugmentedFoot := FreeGroupoid.mk (original (t := 0) Z (Cube.vertex o))
abbrev AugmentedSite := Site (AugmentedFoot Z o)

def blackProjection (u : AugmentedSite Z o) : Site (Cube.Foot o) :=
  ⟨project Z u.face,(uncut (t := 0) Z).functor.map u.route⟩

def siteCoordinate (u : AugmentedSite Z o) : Artin E :=
  Cube.coordinate (blackProjection Z o u)

private theorem projected_incidence {u v : Stage Z ∅ 0} (h : u ≤ v) :
    (uncut (t := 0) Z).functor.map (FreeGroupoid.homMk (homOfLE h)) =
      Cube.incidence (project_monotone Z h) :=
  FreeGroupoid.map_map_homMk _ _

private theorem mapped_face_step (u v : AugmentedSite Z o) (h : u.face ≤ v.face) :
    (uncut (t := 0) Z).functor.map (u.route ≫ FreeGroupoid.homMk (homOfLE h)) =
      (blackProjection Z o u).route ≫ Cube.incidence (project_monotone Z h) := by
  let F := (uncut (t := 0) Z).functor
  exact (F.map_comp _ _).trans (congrArg (fun f => F.map u.route ≫ f) (projected_incidence Z h))

theorem projection_monotone : Monotone (blackProjection Z o) := by
  rintro u v ⟨h,eq⟩
  exact ⟨project_monotone Z h,(mapped_face_step Z o u v h).symm.trans
    (congrArg (uncut (t := 0) Z).functor.map eq)⟩

variable [Finite L] [Finite V]
variable (sy : ∀ a b,E a b → E b a) (ir : ∀ a,¬E a a)

include sy ir in
/-- The projected incidence has the actual lifted Artin displacement
for every original incidence, including mixed red and black faces. -/
theorem augmented_le_iff_coordinates (u v : AugmentedSite Z o) :
    u ≤ v ↔ ∃ f : u.face ≤ v.face,
      siteCoordinate Z o v = siteCoordinate Z o u *
        (Cube.word (Cube.incidence (project_monotone Z f)))⁻¹ := by
  have read (f : u.face ≤ v.face) :
      (Cube.word ((blackProjection Z o u).route ≫ Cube.incidence (project_monotone Z f)))⁻¹ =
        siteCoordinate Z o u * (Cube.word (Cube.incidence (project_monotone Z f)))⁻¹ :=
    (congrArg Inv.inv (Cube.word_comp _ _)).trans (mul_inv_rev _ _)
  constructor
  · rintro ⟨f,h⟩
    have comp := (mapped_face_step Z o u v f).symm.trans
      (congrArg (uncut (t := 0) Z).functor.map h)
    exact ⟨f,(congrArg (fun q => (Cube.word q)⁻¹) comp.symm).trans (read f)⟩
  · rintro ⟨f,h⟩
    refine ⟨f,?_⟩
    have comp : (blackProjection Z o u).route ≫ Cube.incidence (project_monotone Z f) =
        (blackProjection Z o v).route :=
      Cube.word_injective_from_foot sy ir o (inv_injective ((read f).trans h.symm))
    exact (uncut (t := 0) Z).fullyFaithfulFunctor.map_injective
      ((mapped_face_step Z o u v f).trans comp)

include sy ir in
theorem augmented_site_eq_of_face_coordinate {u v : AugmentedSite Z o}
    (face : u.face = v.face) (same : siteCoordinate Z o u = siteCoordinate Z o v) : u = v := by
  obtain ⟨x,r⟩ := u
  obtain ⟨y,s⟩ := v
  change x = y at face
  subst y
  have eq : r = s := by
    apply (uncut (t := 0) Z).fullyFaithfulFunctor.map_injective
    apply Cube.word_injective_from_foot sy ir o
    exact inv_injective same
  cases eq
  rfl

omit [Finite L] [Finite V] in
/-- All lifts of a projected black face can be lifted to any
specified original augmented face over it. -/
theorem augmented_site_of_projection (f : Stage Z ∅ 0) (v : Site (Cube.Foot o))
    (face : project Z f = v.face) :
    ∃ u : AugmentedSite Z o, u.face = f ∧ blackProjection Z o u = v := by
  obtain ⟨c,route⟩ := v
  change project Z f = c at face
  subst c
  have surj : Function.Surjective (fun r : AugmentedFoot Z o ⟶ FreeGroupoid.mk f =>
      (uncut (t := 0) Z).functor.map r) := (uncut (t := 0) Z).fullyFaithfulFunctor.map_surjective
  obtain ⟨s,eq⟩ := surj route
  exact ⟨⟨f,s⟩,rfl,congrArg (fun p => Site.mk (project Z f) p) eq⟩

end
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage.augmented_le_iff_coordinates
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage.augmented_site_of_projection
