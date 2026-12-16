import GroupTree

/-! Two arbitrary free actions become equivariantly isomorphic after adding
a passive copy of the other set. This avoids computing stabilizer orders
when constructing a finite covering of an edge of a graph of groups. -/
namespace MullerSchupp.GroupTree
open MullerSchupp.GroupComparisons (GroupLaw)
local infixl:70 " ⋆ " => GroupLaw.mul
local prefix:max "ι" => GroupLaw.inv
local notation "𝟙" => GroupLaw.one
variable {K X Y : Type} [GroupLaw K]

structure RegularAction (K X : Type) [GroupLaw K] where
  act : K → X → X
  one : ∀ x, act GroupLaw.one x=x
  mul : ∀ k h x, act (GroupLaw.mul k h) x=act k (act h x)
  free : ∀ k x, act k x=x → k=GroupLaw.one

variable (a : RegularAction K X)

def RegularAction.orbit : Setoid X where
  r x y := ∃ k, a.act k x=y
  iseqv := {
    refl x := ⟨𝟙,a.one _⟩
    symm := by
      rintro x y ⟨k,rfl⟩
      exact ⟨ι k,by rw [← a.mul,GroupLaw.inv_mul,a.one]⟩
    trans := by
      rintro x y z ⟨g,rfl⟩ ⟨h,rfl⟩; exact ⟨h ⋆ g,a.mul ..⟩
  }

noncomputable def anchor (x : X) : X :=
  Classical.choose (Quotient.exists_rep (Quotient.mk a.orbit x))

theorem anchor_class (x : X) :
    Quotient.mk a.orbit (anchor a x)=Quotient.mk a.orbit x := Classical.choose_spec (Quotient.exists_rep _)

theorem anchor_eq {x y : X} (e : Quotient.mk a.orbit x=Quotient.mk a.orbit y) :
    anchor a x=anchor a y :=
  congrArg (fun q : Quotient a.orbit => Classical.choose (Quotient.exists_rep q)) e

theorem anchor_act (g : K) (x : X) : anchor a (a.act g x)=anchor a x :=
  anchor_eq a (Quotient.sound (show a.orbit.r x (a.act g x) from ⟨g,rfl⟩)).symm

theorem anchor_id (x : X) : anchor a (anchor a x)=anchor a x := anchor_eq a (anchor_class a x)

theorem reaches (x : X) : ∃ k, a.act k (anchor a x)=x := Quotient.exact (anchor_class a x)
noncomputable def coord (x : X) : K := Classical.choose (reaches a x)
theorem reconstruct_coord (x : X) : a.act (coord a x) (anchor a x)=x := Classical.choose_spec (reaches a x)

theorem unique_coord {x : X} {g h : K} (eq : a.act g x=a.act h x) : g=h := by
  have f := congrArg (a.act (ι h)) eq
  rw [← a.mul,← a.mul,GroupLaw.inv_mul,a.one] at f
  have id := a.free _ _ f
  have val := congrArg (GroupLaw.mul h) id
  simpa [← GroupLaw.assoc] using val

theorem coord_act (g : K) (x : X) : coord a (a.act g x)=g ⋆ coord a x := by
  apply unique_coord a (x := anchor a x)
  have val := reconstruct_coord a (a.act g x)
  rw [anchor_act] at val
  rw [a.mul,reconstruct_coord]
  exact val

theorem coord_base (x : X) : coord a (anchor a x)=𝟙 := by
  apply unique_coord a (x := anchor a x)
  rw [a.one]
  have val := reconstruct_coord a (anchor a x)
  rwa [anchor_id] at val

noncomputable def twist (b : RegularAction K Y) (p : X × Y) : Y × X :=
  (b.act (coord a p.1) (anchor b p.2), a.act (coord b p.2) (anchor a p.1))

theorem twist_symm (b : RegularAction K Y) (p : X × Y) :
    twist b a (twist a b p)=p := by
  obtain ⟨x,y⟩ := p
  simp [twist,coord_act,coord_base,anchor_act,anchor_id,reconstruct_coord]

theorem twist_natural (b : RegularAction K Y) (g : K) (x : X) (y : Y) :
    twist a b (a.act g x,y) = (b.act g (twist a b (x,y)).1,(twist a b (x,y)).2) := by
  simp [twist,coord_act,anchor_act,b.mul]

end MullerSchupp.GroupTree
