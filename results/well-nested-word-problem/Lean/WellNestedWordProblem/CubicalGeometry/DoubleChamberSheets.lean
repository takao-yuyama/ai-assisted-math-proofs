import WellNestedWordProblem.CubicalGeometry.LiftedCubeRigidity

/-! Extend a partial sheet matching by one colour, retaining one
bit on the old edges and flipping it on the fresh seams. -/
namespace WellNestedWordProblem.CubicalGeometry.SquarePaths

noncomputable section

variable {V U : Type} {B : Graded V}

def PartialChamberSheets.empty (B : Graded V) (U : Type) : PartialChamberSheets B U where
  edge _ _ _ _ := False
  inverse _ _ _ := Iff.rfl
  unique := by intro x y edge s t u a b; exact a.elim
  square := by intro x y z w xy yw xz zw diff diag s t u a b; exact a.elim

def PartialChamberSheets.withConstantFactor (P : PartialChamberSheets B U) (R : Type) :
    PartialChamberSheets B (U×R) where
  edge x y s t := P.edge x y s.1 t.1 ∧ s.2=t.2
  inverse e s t := (P.inverse e s.1 t.1).and eq_comm
  unique := by
    intro x y xy s t t' a b
    exact Prod.ext (P.unique xy a.1 b.1) (a.2.symm.trans b.2)
  square := by
    intro x y z w xy yw xz zw different diag s t u left right
    obtain ⟨v,vY,vZ⟩ := P.square xy yw xz zw different diag left.1 right.1
    exact ⟨(v,s.2),⟨vY,left.2.symm⟩,⟨vZ,right.2.symm⟩⟩

def PartialChamberSheets.withConstantBit (P : PartialChamberSheets B U) :
    PartialChamberSheets B (U×Bool) := P.withConstantFactor Bool

variable (P : PartialChamberSheets B U) (fresh : V→V→U→U→Prop)
variable (inverse : ∀ {x y},B.edge x y → ∀ s t,fresh x y s t ↔ fresh y x t s)
variable (unique : ∀ {x y},B.edge x y → ∀ {s t t'},fresh x y s t → fresh x y s t' → t=t')
variable (separate : ∀ {x y},B.edge x y → ∀ {s t t'},P.edge x y s t → fresh x y s t' → False)
variable (noncrossing : ∀ {x y z w},B.edge x y → B.edge y w → B.edge x z → B.edge z w →
  y≠z → x≠w → ∀ {s t u},fresh x y s t → fresh x z s u → False)
variable (mixed : ∀ {x y z w},B.edge x y → B.edge y w → B.edge x z → B.edge z w →
  y≠z → x≠w → ∀ {s t u},P.edge x y s t → fresh x z s u →
    ∃ v,fresh y w t v ∧ P.edge z w u v)

def PartialChamberSheets.addColorWithBit : PartialChamberSheets B (U×Bool) :=
  let candidate (x y : V) (s t : U×Bool) := fresh x y s.1 t.1 ∧ s.2≠t.2
  P.withConstantBit.addColor candidate
    (fun {_ _} xy s t=>(inverse xy s.1 t.1).and ne_comm)
    (fun {_ _} xy {s t t'} a b=>by
      refine Prod.ext (unique xy a.1 b.1) ?_
      have unequal : s.2≠t.2 := a.2
      have unequal' : s.2≠t'.2 := b.2
      cases hs : s.2 <;> cases ht : t.2 <;> cases ht' : t'.2 <;> simp_all)
    (fun {_ _} xy {_ _ _} old next=>separate xy old.1 next.1)
    (fun {_ _ _ _} xy yw xz zw diff diag {_ _ _} left right=>
      noncrossing xy yw xz zw diff diag left.1 right.1)
    (fun {_ _ _ _} xy yw xz zw diff diag {s t u} left right=>by
      obtain ⟨v,Y,Z⟩ := mixed xy yw xz zw diff diag left.1 right.1
      exact ⟨(v,u.2),⟨Y,fun eq=>right.2 (left.2.trans eq)⟩,⟨Z,rfl⟩⟩)

variable {Q : Type} [Group Q] [MulAction Q V]
variable (ρ : Q→V→Equiv.Perm U) (one : ∀ v,ρ 1 v=1)
variable (product : ∀ (g h : Q) (v : V),ρ (g*h) v=ρ g (h • v)*ρ h v)

def sheetActionWithBit (g : Q) (v : V) : Equiv.Perm (U×Bool) :=
  Equiv.prodCongr (ρ g v) (Equiv.refl Bool)

omit [MulAction Q V] in
theorem sheet_action_with_bit_one (one : ∀ v,ρ 1 v=1) (v : V) : sheetActionWithBit ρ 1 v=1 := by
  apply Equiv.ext
  intro x
  have first := congrArg (fun f : Equiv.Perm U=>f x.1) (one v)
  exact Prod.ext first rfl

theorem sheet_action_with_bit_mul (product : ∀ (g h : Q) (v : V),ρ (g*h) v=ρ g (h • v)*ρ h v) (g h : Q) (v : V) :
    sheetActionWithBit ρ (g*h) v=sheetActionWithBit ρ g (h • v)*sheetActionWithBit ρ h v := by
  apply Equiv.ext
  intro x
  have first := congrArg (fun f : Equiv.Perm U=>f x.1) (product g h v)
  exact Prod.ext first rfl

theorem partial_sheet_gluing_with_bit_is_rigid :
    letI := sheetSiteAction ρ one product
    let K := P.addColorWithBit fresh (fun {_ _}=>inverse) (fun {_ _}=>unique)
      (fun {_ _} e {_ _ _}=>separate e) (fun {_ _ _ _} e f g h d a {_ _ _}=>noncrossing e f g h d a)
      (fun {_ _ _ _} e f g h d a {_ _ _}=>mixed e f g h d a)
    RigidLiftedCubes (Q:=Q) Prod.fst P.liftedEdge →
      letI := sheetSiteAction (sheetActionWithBit ρ) (sheet_action_with_bit_one ρ one)
        (sheet_action_with_bit_mul ρ product)
      RigidLiftedCubes (Q:=Q) Prod.fst K.liftedEdge := by
  let _ := sheetSiteAction ρ one product
  intro K known
  let _ := sheetSiteAction (sheetActionWithBit ρ) (sheet_action_with_bit_one ρ one)
    (sheet_action_with_bit_mul ρ product)
  let old := P.liftedEdge
  let next (x y : V×U) := B.edge x.1 y.1 ∧ fresh x.1 y.1 x.2 y.2
  let move (x : V×(U×Bool)) : (V×U)×Bool := ((x.1,x.2.1),x.2.2)
  have corners (x y z w : V×U) (diff : y.1≠z.1) (diag : x.1≠w.1)
      (left : next x y) (right : next x z)
      (baseY : old y w ∨ next y w) (baseZ : old z w ∨ next z w) : False := by
    have yw : B.edge y.1 w.1 := baseY.elim And.left And.left
    have zw : B.edge z.1 w.1 := baseZ.elim And.left And.left
    exact noncrossing left.1 yw right.1 zw diff diag left.2 right.2
  let _ : MulAction Q ((V×U)×Bool) := bitSheetAction
  have rigid := bit_sheet_gluing_preserves_cube_rigidity (Q:=Q) Prod.fst old next known corners
  exact rigid_lifted_cubes_pullback (Q:=Q) (Prod.fst ∘ Prod.fst) move (fun _ _=>rfl) rigid
    (by
      intro x y e
      change B.edge x.1 y.1 ∧
        ((P.edge x.1 y.1 x.2.1 y.2.1 ∧ x.2.2=y.2.2) ∨ (fresh x.1 y.1 x.2.1 y.2.1 ∧ x.2.2≠y.2.2)) at e
      rcases e with ⟨adj,old|new⟩
      · exact .inl ⟨⟨adj,old.1⟩,old.2⟩
      · exact .inr ⟨⟨adj,new.1⟩,new.2⟩)

end
end WellNestedWordProblem.CubicalGeometry.SquarePaths

#print axioms WellNestedWordProblem.CubicalGeometry.SquarePaths.partial_sheet_gluing_with_bit_is_rigid
