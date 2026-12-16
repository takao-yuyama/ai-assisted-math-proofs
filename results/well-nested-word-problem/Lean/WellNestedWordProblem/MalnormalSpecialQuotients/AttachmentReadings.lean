import WellNestedWordProblem.MalnormalSpecialQuotients.GroupoidFrames

/-! To compare two group-valued readings of a terminal component it
suffices to compare red arrows and the named attaching edges. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.Attachments
open CategoryTheory
noncomputable section
variable {B R U K C:Type} [Preorder R] [Group K] (A:Ports B R U)

theorem on_red {D:Type} [Category D] (F:R⥤D) (b:B→D) (f:∀u,b (A.src u)⟶F.obj (A.dst u))
    {x y:R} (h:x⟶y) : (extend A F b f).map ((redFunctor A).map h)=F.map h := rfl

theorem agree (F G:Sites A⥤SingleObj K)
    (red_:∀{x y:R} (a:x⟶y),(F.map ((redFunctor A).map a):K)=G.map ((redFunctor A).map a))
    (port_:∀u,(F.map (homOfLE (attaches A u)):K)=G.map (homOfLE (attaches A u))) :
    ∀{x y:Sites A} (h:x⟶y),(F.map h:K)=G.map h := by
  rintro (x|x) (y|y) h
  · obtain rfl:=show x=y from leOfHom h
    have thin:(h:(black A x)⟶black A x)=𝟙 _:=@Subsingleton.elim _ (Preorder.subsingleton_hom (α:=Sites A) _ _) _ _
    exact (congrArg F.map thin).trans ((F.map_id _).trans ((G.map_id _).symm.trans (congrArg G.map thin.symm)))
  · obtain ⟨u,e,j⟩:=leOfHom h
    subst x
    let p:black A (A.src u)⟶red A (A.dst u):=homOfLE (attaches A u)
    let q:red A (A.dst u)⟶red A y:=(redFunctor A).map (homOfLE j)
    have eq:(h:black A (A.src u)⟶red A y)=p≫q:=@Subsingleton.elim _ (Preorder.subsingleton_hom (α:=Sites A) _ _) _ _
    exact (congrArg F.map eq).trans ((F.map_comp p q).trans ((congrArg₂ (·*·) (red_ (homOfLE j)) (port_ u)).trans
      ((G.map_comp p q).symm.trans (congrArg G.map eq.symm))))
  · exact False.elim (leOfHom h)
  · exact red_ (homOfLE (leOfHom h))

theorem read_inv [Groupoid.{0} C] (F:C⥤SingleObj K) {x y:C} (f:x⟶y) :
    (F.map (Groupoid.inv f):K)=(F.map f)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  change F.map f ≫ F.map (Groupoid.inv f)=𝟙 _
  rw [←F.map_comp,Groupoid.comp_inv,F.map_id]

theorem all_arrows [Category.{0} C] (F G:FreeGroupoid C⥤SingleObj K)
    (small:∀{x y:C} (h:x⟶y),(F.map (FreeGroupoid.homMk h):K)=G.map (FreeGroupoid.homMk h)) :
    ∀{x y:FreeGroupoid C} (p:x⟶y),(F.map p:K)=G.map p := by
  intro x y p
  induction p using FreeGroupoid.hom_rec with
  | homMk h=>exact small h
  | comp f g hf hg=>rw [F.map_comp,G.map_comp]; exact congrArg₂ (·*·) hg hf
  | inv f ih=>
    rw [F.map_inv,G.map_inv,SingleObj.inv_as_inv,SingleObj.inv_as_inv,ih]

end
end WellNestedWordProblem.MalnormalSpecialQuotients.Attachments

