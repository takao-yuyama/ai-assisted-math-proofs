import WellNestedWordProblem.MalnormalSpecialQuotients.GroupoidFrames
import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotCommonSideFaithful

/-! Natural comparisons of inclusion functors identify their
based images after transporting the chosen routes. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.Frames

open CategoryTheory
noncomputable section

variable {C D A B : Type} [Groupoid.{0} C] [Groupoid.{0} D] [Groupoid.{0} A] [Groupoid.{0} B]

/-- The group homomorphism of a functor with its output basepoint
moved along a specified route. -/
def basedFunctorMap (F : C ⥤ D) {x : C} {y : D} (r : y ⟶ F.obj x) : End x →* End y :=
  (changeBase r).comp (F.mapEnd x)

theorem based_functor_comp (S : C ⥤ D) (J : D ⥤ A) {x : C} {y : D} {z : A}
    (r : y ⟶ S.obj x) (start : z ⟶ J.obj y) (p : End x) :
    basedFunctorMap J start (basedFunctorMap S r p) =
      basedFunctorMap (S ⋙ J) (start ≫ J.map r) p := by
  change start ≫ J.map (r ≫ S.map p ≫ Groupoid.inv r) ≫ Groupoid.inv start =
    (start ≫ J.map r) ≫ J.map (S.map p) ≫ Groupoid.inv (start ≫ J.map r)
  simp only [Groupoid.inv_eq_inv,Functor.map_comp,Functor.map_inv,IsIso.inv_comp,Category.assoc]

theorem based_functor_natIso {F H : C ⥤ A} (σ : F ≅ H) {x : C} {z : A} (r : z ⟶ H.obj x) (p : End x) :
    basedFunctorMap F (r ≫ σ.inv.app x) p = basedFunctorMap H r p := by
  have natural := σ.inv.naturality p
  change (r ≫ σ.inv.app x) ≫ F.map p ≫ Groupoid.inv (r ≫ σ.inv.app x) =
    r ≫ H.map p ≫ Groupoid.inv r
  simp only [Groupoid.inv_eq_inv,IsIso.inv_comp,Category.assoc]
  rw [← Category.assoc (σ.inv.app x),←natural,Category.assoc (H.map p),←Category.assoc (σ.inv.app x),
    IsIso.hom_inv_id,Category.id_comp]

/-- The actual based image after mapping to the ambient group
can be read from the naturally equivalent flat inclusion. -/
theorem based_range_comparison (R : C ≌ B) (F : B ⥤ A) (S : C ⥤ D) (J : D ⥤ A)
    (σ : R.functor ⋙ F ≅ S ⋙ J) {x : C} {y : D} {z : A}
    (r : y ⟶ S.obj x) (start : z ⟶ J.obj y) :
    (basedFunctorMap S r).range.map (basedFunctorMap J start) =
      (basedFunctorMap F ((start ≫ J.map r) ≫ σ.inv.app x)).range := by
  let target := (start ≫ J.map r) ≫ σ.inv.app x
  have same (p : End x) :
      basedFunctorMap J start (basedFunctorMap S r p) =
        basedFunctorMap F target (R.functor.mapEnd x p) :=
    (based_functor_comp S J r start p).trans (based_functor_natIso σ (start ≫ J.map r) p).symm
  ext g
  constructor
  · rintro ⟨_,⟨p,rfl⟩,rfl⟩
    exact ⟨R.functor.mapEnd x p,(same p).symm⟩
  · rintro ⟨q,rfl⟩
    let p := R.fullyFaithfulFunctor.preimage q
    refine ⟨basedFunctorMap S r p,⟨p,rfl⟩,?_⟩
    rw [same]
    exact congrArg (basedFunctorMap F target) (R.fullyFaithfulFunctor.map_preimage q)

end
end WellNestedWordProblem.MalnormalSpecialQuotients.Frames

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.Frames.based_range_comparison
