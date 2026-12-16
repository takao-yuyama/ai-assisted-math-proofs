import WellNestedWordProblem.MalnormalSpecialQuotients.BinaryFaceComponents

/-! The component fibres of the actual stage are suborders of the
individual colour orders. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.AttachmentForest

open WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover
noncomputable section

variable {C D : Type} [Preorder C] [Preorder D]

/-- Restrict an order isomorphism to corresponding suborders. -/
def restrictOrderIso (e : C ≃o D) (P : C → Prop) (Q : D → Prop)
    (same : ∀ x,P x ↔ Q (e x)) : {x // P x} ≃o {y // Q y} where
  toFun x := ⟨e x.val,(same _).mp x.property⟩
  invFun y := ⟨e.symm y.val,(same _).mpr ((e.apply_symm_apply y.val).symm ▸ y.property)⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv y := Subtype.ext (e.apply_symm_apply y.val)
  map_rel_iff' := e.map_rel_iff

variable (red : C → Prop)

private theorem black_of_fiber (b : Components (fun u => ¬red u))
    (x : {u // fiber (classify red) (.inl b) u}) : ¬red x.val := by
  intro is_red
  have eq := (red_kind red is_red).symm.trans x.property
  cases eq

private theorem red_of_fiber (c : Components red)
    (x : {u // fiber (classify red) (.inr c) u}) : red x.val := by
  by_contra not_red
  have eq := (black_kind red not_red).symm.trans x.property
  cases eq

def blackFiberOrderIso (b : Components (fun u => ¬red u)) :
    {u // fiber (classify red) (.inl b) u} ≃o
      {x : {u // ¬red u} // classOf x.val x.property = b} where
  toFun x :=
    ⟨⟨x.val,black_of_fiber red b x⟩,Sum.inl.inj ((black_kind red (black_of_fiber red b x)).symm.trans x.property)⟩
  invFun y := ⟨y.val.val,(black_kind red y.val.property).trans (congrArg Sum.inl y.property)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

def redFiberOrderIso (c : Components red) :
    {u // fiber (classify red) (.inr c) u} ≃o
      {x : {u // red u} // classOf x.val x.property = c} where
  toFun x :=
    ⟨⟨x.val,red_of_fiber red c x⟩,Sum.inr.inj ((red_kind red (red_of_fiber red c x)).symm.trans x.property)⟩
  invFun y := ⟨y.val.val,(red_kind red y.val.property).trans (congrArg Sum.inr y.property)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

end
end WellNestedWordProblem.MalnormalSpecialQuotients.AttachmentForest
