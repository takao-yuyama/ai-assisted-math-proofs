import WellNestedWordProblem.MalnormalSpecialQuotients.BasedRangeComparison

/-! A path in an equivalent flat component can be read back in
the actual component while retaining its ambient endpoint route. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.Frames

open CategoryTheory
noncomputable section

variable {C D A B : Type} [Groupoid.{0} C] [Groupoid.{0} D] [Groupoid.{0} A] [Groupoid.{0} B]

theorem lift_route_of_flattening
    (R : C ≌ B) (F : B ⥤ A) (S : C ⥤ D) (J : D ⥤ A)
    (σ : R.functor ⋙ F ≅ S ⋙ J) {x y : C} {z : A}
    (start : z ⟶ (S ⋙ J).obj x) (finish : z ⟶ F.obj (R.functor.obj y))
    (q : R.functor.obj x ⟶ R.functor.obj y)
    (read : (start ≫ σ.inv.app x) ≫ F.map q = finish) :
    ∃ p : x ⟶ y, start ≫ (S ⋙ J).map p = finish ≫ σ.hom.app y := by
  let p := R.fullyFaithfulFunctor.preimage q
  have mapped : R.functor.map p = q := R.fullyFaithfulFunctor.map_preimage q
  have natural := σ.hom.naturality p
  change F.map (R.functor.map p) ≫ σ.hom.app y = σ.hom.app x ≫ (S ⋙ J).map p at natural
  rw [mapped] at natural
  have cancel : σ.inv.app x ≫ σ.hom.app x = 𝟙 _ := (σ.app x).inv_hom_id
  refine ⟨p,?_⟩
  calc
    start ≫ (S ⋙ J).map p =
        (start ≫ σ.inv.app x) ≫ (σ.hom.app x ≫ (S ⋙ J).map p) := by
      rw [Category.assoc,←Category.assoc (σ.inv.app x),cancel,Category.id_comp]
    _ = finish ≫ σ.hom.app y := by rw [←natural,←Category.assoc,read]

theorem compare_reached_route
    (R : C ⥤ B) (F : B ⥤ A) (S : C ⥤ D) (J : D ⥤ A)
    (σ : R ⋙ F ≅ S ⋙ J) {x y : C} {z : A}
    (start : z ⟶ (S ⋙ J).obj x) (finish : z ⟶ (S ⋙ J).obj y)
    (q : x ⟶ y) (read : start ≫ (S ⋙ J).map q = finish) :
    (start ≫ σ.inv.app x) ≫ F.map (R.map q) = finish ≫ σ.inv.app y := by
  have natural := σ.inv.naturality q
  change (S ⋙ J).map q ≫ σ.inv.app y = σ.inv.app x ≫ F.map (R.map q) at natural
  calc
    (start ≫ σ.inv.app x) ≫ F.map (R.map q) =
        start ≫ (σ.inv.app x ≫ F.map (R.map q)) := Category.assoc ..
    _ = start ≫ ((S ⋙ J).map q ≫ σ.inv.app y) := congrArg (start ≫ ·) natural.symm
    _ = (start ≫ (S ⋙ J).map q) ≫ σ.inv.app y := (Category.assoc ..).symm
    _ = _ := congrArg (· ≫ σ.inv.app y) read

end
end WellNestedWordProblem.MalnormalSpecialQuotients.Frames

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.Frames.lift_route_of_flattening
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.Frames.compare_reached_route
