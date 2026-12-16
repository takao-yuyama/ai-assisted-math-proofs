import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotTerminalCones
import WellNestedWordProblem.MalnormalSpecialQuotients.FaceContraction

/-! Collapse each terminal black chamber to its unique ordinary
vertex. This gives an equivalence of the actual edge-path groupoids
of the face categories, and fixes every red face. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot
noncomputable section
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical CategoryTheory
variable {L V I:Type} {E:L→L→Prop} {X:Local E V} (Z:I→Peripheral X) (t:Mask X)

def EndCells := Black t ⊕ (Σi,RedCube (Z i))

namespace EndCells

def cell : EndCells Z t→Cell Z
  | .inl c=>.inl c.val
  | .inr a=>.inr a

instance instPreorder : Preorder (EndCells Z t) where
  le a b:=Cell.Face Z (cell Z t a) (cell Z t b)
  le_refl a:=Cell.Face.refl Z _
  le_trans _ _ _:=Cell.Face.trans Z

variable [Finite L] [Finite V]

def collapse : EndCells Z t→EndCells Z t
  | .inl c=>.inl (Black.point (Black.anchor c) (Black.sheet c))
  | .inr a=>.inr a

theorem monotone : Monotone (collapse Z t) := by
  rintro (a|⟨i,a⟩) (b|⟨j,b⟩) h
  · change Cell.Face Z (.inl a.val) (.inl b.val) at h
    cases h with
    | black face=>
      change Cell.Face Z (.inl (Cube.vertex (Black.anchor a))) (.inl (Cube.vertex (Black.anchor b)))
      rw [Black.invariant face]
      exact .black (.refl _)
  · change Cell.Face Z (.inl a.val) (.inr ⟨j,b⟩) at h
    cases h with
    | attach _ face=>exact .attach j ((Black.cone a).trans face)
  · change Cell.Face Z (.inr ⟨i,a⟩) (.inl b.val) at h
    cases h
  · exact h

theorem below (c:EndCells Z t):collapse Z t c≤c:=by
  cases c with
  | inl a=>exact Cell.Face.black (Black.cone a)
  | inr a=>exact le_rfl

theorem fixed (c:EndCells Z t):collapse Z t (collapse Z t c)=collapse Z t c:=by
  cases c with
  | inl a=>
    apply congrArg Sum.inl
    apply Subtype.ext
    exact congrArg Cube.vertex (Black.stable _ _)
  | inr=>rfl

def pathEquivalence : FreeGroupoid (EndCells Z t) ≌ FreeGroupoid (WellNestedWordProblem.MalnormalSpecialQuotients.ChamberPaths.Fixed (collapse Z t)) :=
  WellNestedWordProblem.MalnormalSpecialQuotients.ChamberPaths.equivalence (collapse Z t) (monotone Z t) (below Z t) (fixed Z t)

@[simp] theorem fixes_red (a:Σi,RedCube (Z i)) : collapse Z t (.inr a)=.inr a := rfl

end EndCells
#print axioms EndCells.pathEquivalence
end
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot

