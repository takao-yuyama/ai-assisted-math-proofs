import WellNestedWordProblem.MalnormalSpecialQuotients.FaceContraction

/-! The order comparison used in the flat chamber construction
is the identity on a face that was already fixed by flattening. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.ChamberPaths

open CategoryTheory
noncomputable section

variable {C D : Type} [Preorder C] [Preorder D]

theorem ordered_iso_hom_at_eq (F G : C ⥤ D) (below : ∀ x,F.obj x ≤ G.obj x)
    (x : C) (same : F.obj x = G.obj x) :
    (orderedIso F G below).hom.app (FreeGroupoid.mk x) = eqToHom (congrArg FreeGroupoid.mk same) := by
  rw [orderedIso,FreeGroupoid.liftNatIso_hom_app]
  change FreeGroupoid.homMk (homOfLE (below x)) = _
  have compare : homOfLE (below x) = eqToHom same := Subsingleton.elim _ _
  rw [compare]
  have into {a b : D} (h : a = b) :
      FreeGroupoid.homMk (eqToHom h) = eqToHom (congrArg FreeGroupoid.mk h) := by
    subst b
    exact (FreeGroupoid.of D).map_id a
  exact into same

variable {A B : Type} [Preorder A] [Preorder B]

def orderCompositionIso (S : C ⥤ A) (J : A ⥤ D) (R : C ⥤ B) (F : B ⥤ D)
    (below : ∀ x, (R ⋙ F).obj x ≤ (S ⋙ J).obj x) :
    FreeGroupoid.map R ⋙ FreeGroupoid.map F ≅ FreeGroupoid.map S ⋙ FreeGroupoid.map J :=
  (FreeGroupoid.mapComp R F).symm ≪≫ orderedIso (R ⋙ F) (S ⋙ J) below ≪≫ FreeGroupoid.mapComp S J

theorem order_composition_hom_at_eq
    (S : C ⥤ A) (J : A ⥤ D) (R : C ⥤ B) (F : B ⥤ D)
    (below : ∀ x, (R ⋙ F).obj x ≤ (S ⋙ J).obj x)
    (x : C) (same : (R ⋙ F).obj x = (S ⋙ J).obj x) :
    (orderCompositionIso S J R F below).hom.app (FreeGroupoid.mk x) =
      eqToHom (congrArg FreeGroupoid.mk same) := by
  simp only [orderCompositionIso,Iso.trans_hom,Iso.symm_hom,NatTrans.comp_app,
    FreeGroupoid.mapComp_inv_app,FreeGroupoid.mapComp_hom_app]
  let h := (orderedIso (R ⋙ F) (S ⋙ J) below).hom.app (FreeGroupoid.mk x)
  exact (Category.id_comp (h ≫ 𝟙 _)).trans ((Category.comp_id h).trans
    (ordered_iso_hom_at_eq (R ⋙ F) (S ⋙ J) below x same))

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ChamberPaths

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ChamberPaths.order_composition_hom_at_eq
