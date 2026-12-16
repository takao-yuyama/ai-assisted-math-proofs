import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinTreeCoordinates

/-! A point on a free-tree segment belongs to one of the
other two sides of any triangle. This gives the convexity of
each coordinate tree hull without bounding the alphabet. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.FreeTree
open WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords
variable {T:Type} [DecidableEq T]
def d (x y:FreeGroup T):Nat:=FreeGroup.norm (x⁻¹*y)
theorem rev (x y:FreeGroup T):d x y=d y x:=by rw [d,d,←FreeGroup.norm_inv_eq,mul_inv_rev,inv_inv]
theorem tri (x y z:FreeGroup T):d x z≤d x y+d y z:=by
  simpa only [d,mul_assoc,mul_inv_cancel_left] using FreeGroup.norm_mul_le (x⁻¹*y) (y⁻¹*z)
theorem refl_ (x:FreeGroup T):d x x=0:=by simp [d]

def Straight (x z:FreeGroup T):Prop:=d x z=FreeGroup.norm x+FreeGroup.norm z

theorem straight_iff (x z:FreeGroup T):Straight x z ↔
    ∀d∈x.toWord.head?,d∉z.toWord.head?:=by
  have equ:Straight x z ↔ FreeGroup.IsReduced (x⁻¹.toWord++z.toWord):=by
    change FreeGroup.norm (x⁻¹*z)=FreeGroup.norm x+FreeGroup.norm z ↔ _
    rw [←FreeGroup.norm_inv_eq (x:=x)]
    constructor
    · intro eq
      have s: (x⁻¹*z).toWord=x⁻¹.toWord++z.toWord:=(FreeGroup.toWord_mul_sublist ..).eq_of_length (by simpa only [FreeGroup.norm,List.length_append] using eq)
      rw [←s];exact FreeGroup.isReduced_toWord
    · intro reduced
      rw [FreeGroup.norm,FreeGroup.toWord_mul,reduced.reduce_eq,List.length_append];rfl
  rw [equ]
  have rleft:=FreeGroup.isReduced_toWord (x:=x⁻¹)
  have rright:=FreeGroup.isReduced_toWord (x:=z)
  rw [FreeGroup.IsReduced,List.isChain_append]
  simp only [show List.IsChain _ x⁻¹.toWord from rleft,show List.IsChain _ z.toWord from rright,true_and]
  rw [FreeGroup.toWord_inv]
  cases ex:x.toWord with
  | nil=>simp [FreeGroup.invRev]
  | cons f rx=>
    obtain ⟨a,s⟩:=f
    rw [FreeGroup.invRev_cons]
    change (∀k∈(FreeGroup.invRev rx++[(a,!s)]).getLast?,∀j∈z.toWord.head?,k.1=j.1→k.2=j.2) ↔ _
    cases ez:z.toWord with
    | nil=>simp
    | cons g rz=>
      obtain ⟨b,t⟩:=g
      cases s <;>cases t <;>simp [Prod.mk.injEq] <;> exact ne_comm

theorem fork (x v z y:FreeGroup T) (middle:d x v+d v z=d x z):
    d y v+d v x=d y x ∨ d y v+d v z=d y z:=by
  let X:=v⁻¹*x
  let Y:=v⁻¹*y
  let Z:=v⁻¹*z
  have changeBase (a b:FreeGroup T):d (v⁻¹*a) (v⁻¹*b)=d a b:=by simp [d,mul_assoc]
  have straight:Straight X Z:=by
    change d (v⁻¹*x) (v⁻¹*z)=d v x+d v z
    rw [changeBase,rev v x,middle]
  have either:Straight Y X ∨ Straight Y Z:=by
    simp only [straight_iff] at straight ⊢
    by_cases ok:∀w∈Y.toWord.head?,w∉X.toWord.head?
    · exact .inl ok
    · right
      push_neg at ok
      obtain ⟨w,hw,hx⟩:=ok
      intro e he hz
      have same:w=e:=(Option.mem_def.mp hw).symm.trans (Option.mem_def.mp he) |> Option.some.inj
      exact straight w hx (same ▸ hz)
  have get (b:FreeGroup T) (h:Straight Y (v⁻¹*b)):d y v+d v b=d y b:=by
    change d (v⁻¹*y) (v⁻¹*b)=d v y+d v b at h
    rw [changeBase,rev v y] at h
    exact h.symm
  exact either.imp (get x) (get z)

#print axioms fork
end WellNestedWordProblem.MalnormalSpecialQuotients.FreeTree
