import WellNestedWordProblem.MalnormalSpecialQuotients.NormalModelFillings

/-! The finite frames used to separate indexed walls preserve
the hypothesis of having a finite-index special subgroup. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients

variable {G Q : Type} [Group G] [Group Q]

def finiteFrameSlice : Subgroup (G×Q) := (MonoidHom.snd G Q).ker

def groupEquivFiniteFrameSlice : G≃*finiteFrameSlice (G:=G) (Q:=Q) where
  toFun g := ⟨(g,1),rfl⟩
  invFun x := x.val.1
  left_inv _ := rfl
  right_inv x := Subtype.ext (Prod.ext rfl (show x.val.2=1 from x.property).symm)
  map_mul' _ _ := Subtype.ext (Prod.ext rfl (mul_one (1 : Q)).symm)

theorem virtual_model_of_product_with_finite_frame [Finite Q] (model : VirtualFiniteSpecialModel G) :
    VirtualFiniteSpecialModel (G×Q) := by
  let _ : (finiteFrameSlice (G:=G) (Q:=Q)).FiniteIndex :=
    inferInstanceAs (MonoidHom.snd G Q).ker.FiniteIndex
  exact virtual_model_of_finite_index _ (model_transport groupEquivFiniteFrameSlice model)

end WellNestedWordProblem.MalnormalSpecialQuotients

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.virtual_model_of_product_with_finite_frame
