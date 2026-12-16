import WellNestedWordProblem.MalnormalSpecialQuotients.AttachingCategory
import WellNestedWordProblem.MalnormalSpecialQuotients.AugmentedTerminal

/-! The terminal chamber has the edge-path groupoid of the graph
obtained by attaching each peripheral vertex of the prescribed
sheet to its image in the discrete base vertex set. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot
noncomputable section
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical CategoryTheory WellNestedWordProblem.MalnormalSpecialQuotients.Attachments
variable {L V I:Type} {E:L→L→Prop} {X:Local E V} [Finite L] [Finite V]
variable (Z:I→Peripheral X) (t:Mask X)

def Red := Σi,RedCube (Z i)
def Ends := Σi,(Z i).W

namespace EndCells

instance instPreorderRed : Preorder (Red Z) where
  le a b:=Cell.Face Z (.inr a) (.inr b)
  le_refl _:=Cell.Face.refl Z _
  le_trans _ _ _:=Cell.Face.trans Z

def portSite (u:Ends Z):V:=(Z u.1).vertex u.2
def portRed (u:Ends Z):Red Z:=⟨u.1,RedCube.vertex (u.2,t)⟩

theorem same_red_index {i j:I} {a:RedCube (Z i)} {b:RedCube (Z j)}
    (h:Cell.Face Z (.inr ⟨i,a⟩) (.inr ⟨j,b⟩)) : i=j := by cases h; rfl

theorem red_face {i:I} {a b:RedCube (Z i)}
    (h:Cell.Face Z (.inr ⟨i,a⟩) (.inr ⟨i,b⟩)) : RedCube.Face a b := by cases h; assumption

theorem port_unique {u v:Ends Z} (same:portSite Z u=portSite Z v) (r:Red Z)
    (hu:portRed Z t u≤r) (hv:portRed Z t v≤r) : u=v := by
  obtain ⟨i,u⟩:=u
  obtain ⟨j,v⟩:=v
  obtain ⟨k,r⟩:=r
  change Cell.Face Z (.inr ⟨i,RedCube.vertex (u,t)⟩) (.inr ⟨k,r⟩) at hu
  obtain rfl:=same_red_index Z hu
  change Cell.Face Z (.inr ⟨j,RedCube.vertex (v,t)⟩) (.inr ⟨i,r⟩) at hv
  obtain rfl:=(same_red_index Z hv).symm
  have h:=red_face Z hu
  have h':=red_face Z hv
  have eq:(Z i).vertex u=(Z i).vertex v:=same
  let p:Sheets X:=((Z i).vertex u,t)
  let A:Black t:=Black.point p rfl
  have base:Cube.Face A.val r.base:=h.base
  obtain ⟨w,_,only⟩:=RedCube.mixed_corner (C:=A) (B:=r) base
  have ueq:(u,t)=w:=only _ ⟨(Black.stable p rfl).symm,h⟩
  have vp:((Z i).vertex v,t)=p:=Prod.ext eq.symm rfl
  have veq:(v,t)=w:=only _ ⟨vp.trans (Black.stable p rfl).symm,h'⟩
  exact congrArg (Sigma.mk i) (congrArg Prod.fst (ueq.trans veq.symm))

def ports : Ports V (Red Z) (Ends Z):=⟨portSite Z,portRed Z t,port_unique Z t⟩

def shrink : EndCells Z t→Sites (ports Z t)
  | .inl c=>.inl (Black.anchor c).1
  | .inr a=>.inr a

def expand : Sites (ports Z t)→EndCells Z t
  | .inl p=>.inl (Black.point (p,t) rfl)
  | .inr a=>.inr a

theorem shrink_monotone : Monotone (shrink Z t) := by
  rintro (a|⟨i,a⟩) (b|⟨j,b⟩) face
  · change Cell.Face Z (.inl a.val) (.inl b.val) at face
    cases face with | black h=>exact congrArg Prod.fst (Black.invariant h)
  · change Cell.Face Z (.inl a.val) (.inr ⟨j,b⟩) at face
    cases face with
    | attach _ h=>
      obtain ⟨⟨w,s⟩,⟨eq,sub⟩,_⟩:=RedCube.mixed_corner (C:=a) h
      have st:s=t:=(congrArg Prod.snd eq).trans (Black.sheet a)
      subst s
      exact ⟨⟨j,w⟩,congrArg Prod.fst eq,Cell.Face.red j sub⟩
  · change Cell.Face Z (.inr ⟨i,a⟩) (.inl b.val) at face; cases face
  · exact face

theorem expand_monotone : Monotone (expand Z t) := by
  rintro (a|⟨i,a⟩) (b|⟨j,b⟩) face
  · obtain rfl:=show a=b from face; exact le_rfl
  · obtain ⟨⟨k,w⟩,eq,h⟩:=face
    change Cell.Face Z (.inr ⟨k,RedCube.vertex (w,t)⟩) (.inr ⟨j,b⟩) at h
    obtain rfl:=same_red_index Z h
    have sub:=red_face Z h
    obtain rfl:=show (Z k).vertex w=a from eq
    exact Cell.Face.attach k sub.base
  · exact False.elim face
  · exact face

def attachmentEquivalence : FreeGroupoid (EndCells Z t) ≌ FreeGroupoid (Sites (ports Z t)) := by
  apply WellNestedWordProblem.MalnormalSpecialQuotients.ChamberPaths.twoMaps (shrink_monotone Z t).functor (expand_monotone Z t).functor
  · rintro (a|r)
    · have eq:((Black.anchor a).1,t)=Black.anchor a:=Prod.ext rfl (Black.sheet a).symm
      change Cell.Face Z (.inl (Cube.vertex ((Black.anchor a).1,t))) (.inl a.val)
      rw [eq]; exact .black (Black.cone a)
    · exact le_rfl
  · rintro (b|r)
    · exact congrArg Prod.fst (Black.stable (X:=X) (b,t) rfl)
    · exact le_rfl

#print axioms attachmentEquivalence
end EndCells
end
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot

