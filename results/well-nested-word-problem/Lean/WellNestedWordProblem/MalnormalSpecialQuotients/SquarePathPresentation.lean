import WellNestedWordProblem.MalnormalSpecialQuotients.ArbitraryCovers
import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotWalls
import WellNestedWordProblem.MalnormalSpecialQuotients.CanonicalPaths

/-! The square presentation of a labelled local map retains a
generator for every actual oriented edge. In particular two
original edges with the same label are distinguished. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.SquarePaths
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot Function
variable {L V:Type} {E:L→L→Prop} (X:Local E V)

def directed (s:Bool) (a:L) (x y:V) (e:step X s a x y) : FreeGroup (Original X) :=
  match s with
  | true=>FreeGroup.of ⟨(a,x,y),e⟩
  | false=>(FreeGroup.of ⟨(a,y,x),e⟩)⁻¹

def relations : Set (FreeGroup (Original X)) := {r|
  ∃(a b:L) (_:E a b) (s t:Bool) (x y z w:V)
    (xy:step X s a x y) (xz:step X t b x z) (yw:step X t b y w) (zw:step X s a z w),
    r=(directed X s a x y xy*directed X t b y w yw)*(directed X t b x z xz*directed X s a z w zw)⁻¹}

abbrev EdgeGroup:=PresentedGroup (relations X)

def letter (s:Bool) (a:L) (x y:V) (e:step X s a x y) : EdgeGroup X :=
  PresentedGroup.mk (relations X) (directed X s a x y e)

theorem boundary {a b:L} (c:E a b) {s t:Bool} {x y z w:V}
    (xy:step X s a x y) (xz:step X t b x z) (yw:step X t b y w) (zw:step X s a z w) :
    letter X s a x y xy*letter X t b y w yw=letter X t b x z xz*letter X s a z w zw := by
  have eq:=PresentedGroup.mk_eq_mk_of_mul_inv_mem (rels:=relations X) ⟨a,b,c,s,t,x,y,z,w,xy,xz,yw,zw,rfl⟩
  simpa [letter] using eq

theorem backwards (a:L) {x y:V} (e:X.edge a x y) : letter X false a y x e=(letter X true a x y e)⁻¹:=map_inv _ _

abbrev Points:=V×EdgeGroup X
def liftStep (s:Bool) (a:L) (p q:Points X) := ∃e:step X s a p.1 q.1,q.2=p.2*letter X s a p.1 q.1 e

theorem lift_inverse (a:L) : liftStep X false a=swap (liftStep X true a) := by
  funext x y
  apply propext
  constructor <;> rintro ⟨e,h⟩
  · rw [backwards X a e] at h
    exact ⟨e,(eq_mul_inv_iff_mul_eq.mp h).symm⟩
  · refine ⟨e,?_⟩
    rw [backwards X a e,eq_mul_inv_iff_mul_eq]
    exact h.symm

theorem lift_corners (s t:Bool) (a b:L) (c:E a b) : Corners (liftStep X s a) (liftStep X t b) := by
  rintro x y z ⟨xy,hy⟩ ⟨xz,hz⟩
  obtain ⟨w,yw,zw⟩:=signed_corners X s t a b c xy xz
  refine ⟨(w,y.2*letter X t b y.1 w yw),⟨yw,rfl⟩,⟨zw,?_⟩⟩
  change y.2*letter X t b y.1 w yw=z.2*letter X s a z.1 w zw
  rw [hy,hz,mul_assoc,mul_assoc,boundary X c xy xz yw zw]

def universal : Local E (Points X) where
  edge:=liftStep X true
  injective_edges a:=by
    constructor
    · rintro ⟨x,r⟩ ⟨y,s⟩ ⟨z,t⟩ ⟨e,h⟩ ⟨f,k⟩
      obtain rfl:=show y=z from (X.injective_edges a).next e f
      exact Prod.ext rfl (h.trans k.symm)
    · rintro ⟨x,r⟩ ⟨y,s⟩ ⟨z,t⟩ ⟨e,h⟩ ⟨f,k⟩
      obtain rfl:=show y=z from (X.injective_edges a).prev e f
      exact Prod.ext rfl (mul_right_cancel (h.symm.trans k))
  corners a b c:=by
    refine ⟨lift_corners X true true a b c,?_,?_,?_⟩
    · rw [←lift_inverse]; exact lift_corners X false true a b c
    · rw [←lift_inverse]; exact lift_corners X true false a b c
    · rw [←lift_inverse,←lift_inverse]; exact lift_corners X false false a b c

theorem covers (a:L) : Over ((universal X).edge a) (X.edge a) Prod.fst where
  projects h:=h.choose
  outward {u b} h:=⟨(b,u.2*letter X true a u.1 b h),rfl,h,rfl⟩
  inward {u b} h:=⟨(b,u.2*(letter X true a b u.1 h)⁻¹),rfl,h,by simp⟩

theorem lift {x y:V} {g:Artin E} (p:Path X x g y) : ∀u:EdgeGroup X,∃v,Path (universal X) (x,u) g (y,v) := by
  induction p with
  | nil=>exact fun u=>⟨u,.nil _⟩
  | plus a _ e ih=>
    intro u
    obtain ⟨v,q⟩:=ih u
    exact ⟨v*letter X true a _ _ e,q.plus a ⟨e,rfl⟩⟩
  | minus a _ e ih=>
    intro u
    obtain ⟨v,q⟩:=ih u
    exact ⟨v*(letter X true a _ _ e)⁻¹,q.minus a ⟨e,by simp⟩⟩

theorem unique [Finite V] {x y z:Points X} {g:Artin E}
    (p:Path (universal X) x g y) (q:Path (universal X) x g z) : y=z :=
  (upstairsAction X _ _ (covers X) g).injective ((upstairs_path_action X _ _ (covers X) p).trans (upstairs_path_action X _ _ (covers X) q).symm)

#print axioms unique
end WellNestedWordProblem.MalnormalSpecialQuotients.SquarePaths

