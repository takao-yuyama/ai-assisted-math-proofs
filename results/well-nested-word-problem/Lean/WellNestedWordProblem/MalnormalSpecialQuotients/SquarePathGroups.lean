import WellNestedWordProblem.MalnormalSpecialQuotients.SquarePathPresentation

/-! The based subgroup of the square presentation is isomorphic to
the specified Salvetti loop group. Thus the use of right-angled
Artin labels has precisely the square homotopies of the local
complex on paths, including disconnected local maps. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.SquarePaths
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot
variable {L V:Type} {E:L→L→Prop} (X:Local E V)

def name : FreeGroup (Original X)→*Artin E:=FreeGroup.lift (fun v=>gen E v.val.1)
def signed (s:Bool) (a:L) : Artin E:=if s then gen E a else (gen E a)⁻¹

theorem name_directed (s:Bool) (a:L) {x y:V} (e:step X s a x y) : name X (directed X s a x y e)=signed (E:=E) s a := by
  cases s <;> simp [name,directed,signed]

def erase : EdgeGroup X→*Artin E:=PresentedGroup.toGroup (f:=fun v:Original X=>gen E v.val.1) (by
  rintro _ ⟨a,b,c,s,t,x,y,z,w,xy,xz,yw,zw,rfl⟩
  change name X _=1
  rw [map_mul,map_inv,map_mul,map_mul,name_directed,name_directed,name_directed,name_directed]
  have comm:Commute (signed (E:=E) s a) (signed (E:=E) t b):=by
    have k:=gen_commute c
    cases s <;> cases t
    · exact k.inv_inv
    · exact k.inv_left
    · exact k.inv_right
    · exact k
  rw [comm.eq,mul_inv_cancel])

theorem erase_letter (s:Bool) (a:L) {x y:V} (e:step X s a x y) : erase X (letter X s a x y e)=signed (E:=E) s a := by
  cases s with
  | true=>exact PresentedGroup.toGroup.of ..
  | false=>rw [backwards X a e,map_inv]; exact congrArg Inv.inv (PresentedGroup.toGroup.of ..)

theorem evaluated {p q:Points X} {g:Artin E} (walk:Path (universal X) p g q) :
    erase X q.2=erase X p.2*g := by
  induction walk with
  | nil=>simp
  | plus a _ edge ih=>
    obtain ⟨e,h⟩:=edge
    rw [h,map_mul,erase_letter,ih,mul_assoc]; rfl
  | minus a _ edge ih=>
    obtain ⟨e,h⟩:=edge
    rw [←mul_assoc,←ih,h,map_mul,erase_letter]
    exact (mul_inv_cancel_right _ _).symm

theorem translated {p q:Points X} {g:Artin E} (walk:Path (universal X) p g q) (k:EdgeGroup X) :
    Path (universal X) (p.1,k*p.2) g (q.1,k*q.2) := by
  have old (a:L) {u v:Points X} (e:(universal X).edge a u v) :
      (universal X).edge a (u.1,k*u.2) (v.1,k*v.2):=by
    obtain ⟨orig,eq⟩:=e
    exact ⟨orig,(congrArg (k*·) eq).trans (mul_assoc ..).symm⟩
  induction walk with
  | nil=>exact .nil _
  | plus a _ e ih=>exact ih.plus a (old a e)
  | minus a _ e ih=>exact ih.minus a (old a e)

variable [Finite V] (o:V)
noncomputable def endWord (g:loops X o) : EdgeGroup X := (lift X g.property 1).choose
theorem reached (g:loops X o) : Path (universal X) (o,1) g.val (o,endWord X o g) := (lift X g.property 1).choose_spec

noncomputable def spelling : loops X o→*EdgeGroup X where
  toFun:=endWord X o
  map_one':=congrArg Prod.snd (unique X (reached X o 1) (Path.nil (o,1)))
  map_mul' g h:=by
    have q:=translated X (reached X o h) (endWord X o g)
    simp only [mul_one] at q
    exact congrArg Prod.snd (unique X (reached X o (g*h)) ((reached X o g).append q))

theorem erase_spelling (g:loops X o) : erase X (spelling X o g)=g.val := by
  change erase X (endWord X o g)=g.val
  simpa using evaluated X (reached X o g)

theorem faithful : Function.Injective (spelling X o) :=
  fun x y h=>Subtype.ext ((erase_spelling X o x).symm.trans ((congrArg (erase X) h).trans (erase_spelling X o y)))

noncomputable def basedEquiv : loops X o ≃* (spelling X o).range := MonoidHom.ofInjective (faithful X o)

theorem range_iff (k:EdgeGroup X) : k∈(spelling X o).range ↔ ∃g,Path (universal X) (o,1) g (o,k) := by
  constructor
  · rintro ⟨g,rfl⟩; exact ⟨_,reached X o g⟩
  · rintro ⟨g,path⟩
    have down {p q:Points X} {a:Artin E} (w:Path (universal X) p a q) : Path X p.1 a q.1:=by
      induction w with
      | nil=>exact .nil _
      | plus a _ e ih=>exact ih.plus a e.choose
      | minus a _ e ih=>exact ih.minus a e.choose
    let h:loops X o:=⟨g,down path⟩
    exact ⟨h,congrArg Prod.snd (unique X (reached X o h) path)⟩

#print axioms basedEquiv
#print axioms range_iff
end WellNestedWordProblem.MalnormalSpecialQuotients.SquarePaths

