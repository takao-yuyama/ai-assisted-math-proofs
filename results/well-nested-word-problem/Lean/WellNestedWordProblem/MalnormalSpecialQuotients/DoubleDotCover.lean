import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotWalls
import WellNestedWordProblem.MalnormalSpecialQuotients.CanonicalPaths

/-! Toggle the coordinate of the actual crossed hyperplane. Filling
every square in the finite parity cover follows from equality of
opposite hyperplanes, including the two mixed orientations. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical Function
variable {L V:Type} {E:L→L→Prop} (X:Local E V)
abbrev Sheets:=V×Mask X

def marked (s:Bool) (a:L) (p q:Sheets X) := ∃e:step X s a p.1 q.1,q.2=p.2+unit X (crossed X s a p.1 q.1 e)

theorem reverse_eq (a:L) : marked X false a=swap (marked X true a):=by
  funext p q
  apply propext
  constructor <;> rintro ⟨e,eq⟩ <;> exact ⟨e,(toggle_inverse X).mp eq⟩

theorem marked_corner (s t:Bool) (a b:L) (h:E a b) : Corners (marked X s a) (marked X t b):=by
  rintro x y z ⟨xy,hy⟩ ⟨xz,hz⟩
  obtain ⟨w,yw,zw⟩:=signed_corners X s t a b h xy xz
  refine ⟨(w,y.2+unit X (crossed X t b y.1 w yw)),⟨yw,rfl⟩,⟨zw,?_⟩⟩
  change y.2+unit X (crossed X t b y.1 w yw)=z.2+unit X (crossed X s a z.1 w zw)
  rw [hy,hz,←parallel X s t a b (.inl h) xy xz yw zw,←parallel X t s b a (.inr h) xz xy zw yw,add_right_comm]

def cover : Local E (Sheets X) where
  edge a:=marked X true a
  injective_edges a:=by
    constructor
    · rintro x y z ⟨e,h⟩ ⟨f,k⟩
      have first:y.1=z.1:=(X.injective_edges a).next e f
      apply Prod.ext first
      rcases x with ⟨x,s⟩; rcases y with ⟨y,t⟩; rcases z with ⟨z,u⟩
      dsimp only at first; subst z
      exact h.trans k.symm
    · rintro x y z ⟨e,h⟩ ⟨f,k⟩
      have first:y.1=z.1:=(X.injective_edges a).prev e f
      apply Prod.ext first
      rcases x with ⟨x,s⟩; rcases y with ⟨y,t⟩; rcases z with ⟨z,u⟩
      dsimp only at first; subst z
      exact add_right_cancel (h.symm.trans k)
  corners a b e:=by
    refine ⟨marked_corner X true true a b e,?_,?_,?_⟩
    · rw [←reverse_eq]; exact marked_corner X false true a b e
    · rw [←reverse_eq]; exact marked_corner X true false a b e
    · rw [←reverse_eq,←reverse_eq]; exact marked_corner X false false a b e

theorem lift {x y:V} {g:Artin E} (p:Path X x g y) (s:Mask X) : ∃t,Path (cover X) (x,s) g (y,t):=by
  induction p with
  | nil => exact ⟨s,.nil _⟩
  | plus a _ e ih =>
    obtain ⟨t,q⟩:=ih
    exact ⟨t+unit X (wall X a e),q.plus a ⟨e,rfl⟩⟩
  | minus a _ e ih =>
    obtain ⟨t,q⟩:=ih
    exact ⟨t+unit X (wall X a e),q.minus a ⟨e,(toggle_inverse X (h:=wall X a e)).mp rfl⟩⟩

theorem forget {p q:Sheets X} {g:Artin E} (path:Path (cover X) p g q) : Path X p.1 g q.1 := by
  induction path with
  | nil => exact .nil _
  | plus a _ e ih => exact ih.plus a e.choose
  | minus a _ e ih => exact ih.minus a e.choose

def shift (u:Mask X) (p:Sheets X) : Sheets X:=(p.1,p.2+u)

theorem translated {p q:Sheets X} {g:Artin E} (walk:Path (cover X) p g q) (u:Mask X) :
    Path (cover X) (shift X u p) g (shift X u q) := by
  have translate (a:L) {p q:Sheets X} (edge:(cover X).edge a p q) : (cover X).edge a (shift X u p) (shift X u q) :=by
    obtain ⟨e,eq⟩:=edge
    refine ⟨e,?_⟩
    change q.2+u=p.2+u+unit X (crossed X true a p.1 q.1 e)
    rw [eq,add_right_comm]
  induction walk with
  | nil => exact .nil _
  | plus a _ e ih => exact ih.plus a (translate a e)
  | minus a _ e ih => exact ih.minus a (translate a e)

#print axioms cover
#print axioms lift
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot

