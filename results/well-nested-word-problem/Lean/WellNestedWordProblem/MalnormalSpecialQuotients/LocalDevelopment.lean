import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinPathNormalization
import WellNestedWordProblem.MalnormalSpecialQuotients.CanonicalPaths

/-! The actual developed vertex set of a finite labelled local
map is a convex subset of the Artin Cayley graph. Its loop group
acts freely, and its orbits are exactly the fibres over vertices
of the local map, including when the base has several vertices. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.Development
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot
variable {L V:Type} {E:L→L→Prop} (X:Local E V)

theorem reads_append {x y z:V} {u v:Word L} (p:Reads X x u y) (q:Reads X y v z):Reads X x (u++v) z:=by
  induction p with
  | nil=>exact q
  | cons d edge _ ih=>exact .cons d edge (ih q)

theorem reads_split {x z:V} (u v:Word L) (p:Reads X x (u++v) z):∃y,Reads X x u y ∧ Reads X y v z:=by
  induction u generalizing x with
  | nil=>exact ⟨x,.nil _,p⟩
  | cons d u ih=>
    cases p with | cons _ e q=>
      obtain ⟨y,r,s⟩:=ih q
      exact ⟨y,.cons d e r,s⟩

theorem path_of_reads {x y:V} {w:Word L} (p:Reads X x w y):Path X x (eval E w) y:=by
  induction p with
  | nil=>exact .nil _
  | cons d edge _ ih=>
    obtain ⟨a,s⟩:=d
    cases s
    · exact (Path.backward a edge).append ih
    · exact (Path.forward a edge).append ih

theorem spell {x y:V} {g:Artin E} (p:Path X x g y):∃w:Word L,eval E w=g ∧ Reads X x w y:=by
  induction p with
  | nil=>exact ⟨[],rfl,.nil _⟩
  | plus a _ edge ih=>
    obtain ⟨w,e,r⟩:=ih
    exact ⟨w++[(a,true)],by simp [e,letter,SquarePaths.signed],reads_append X r (.cons _ edge (.nil _))⟩
  | minus a _ edge ih=>
    obtain ⟨w,e,r⟩:=ih
    exact ⟨w++[(a,false)],by simp [e,letter,SquarePaths.signed],reads_append X r (.cons _ edge (.nil _))⟩

def sites (o:V):Set (Artin E):={g|∃v,Path X o g v}

theorem convex (o:V) {g h:Artin E} (gg:g∈sites X o) (hh:h∈sites X o)
    (u v:Word L) (eq:eval E (u++v)=g⁻¹*h) (short:Minimal E (u++v)):
    g*eval E u∈sites X o:=by
  obtain ⟨x,p⟩:=gg
  obtain ⟨y,q⟩:=hh
  obtain ⟨w,f,walk⟩:=spell X (p.reverse.append q)
  obtain ⟨z,up,vp⟩:=reads_split X u v (any_shortest X walk short (eq.trans f.symm))
  exact ⟨z,p.append (path_of_reads X up)⟩

def deck (o:V):MulAction (loops X o) (sites X o) where
  smul h g:=⟨h.val*g.val,by obtain ⟨v,p⟩:=g.property;exact ⟨v,h.property.append p⟩⟩
  one_smul g:=Subtype.ext (one_mul _)
  mul_smul g h x:=Subtype.ext (mul_assoc ..)
variable [Finite V]
noncomputable def proj (o:V) (g:sites X o):V:=g.property.choose
theorem reaches (o:V) (g:sites X o):Path X o g.val (proj X o g):=g.property.choose_spec

theorem deck_fibers (o:V) (g h:sites X o):
    letI:=deck X o
    proj X o g=proj X o h ↔ ∃k:loops X o,k•h=g:=by
  letI:=deck X o
  constructor
  · intro same
    obtain p:=reaches X o g
    rw [same] at p
    exact ⟨⟨g.val*h.val⁻¹,p.append (reaches X o h).reverse⟩,Subtype.ext (inv_mul_cancel_right ..)⟩
  · rintro ⟨k,rfl⟩
    have left:=path_action X (reaches X o (k•h))
    have right:=path_action X (k.property.append (reaches X o h))
    exact (actionHom X (k.val*h.val)).injective (left.trans right.symm)

theorem deck_free (o:V) (g:sites X o) (k:loops X o):
    letI:=deck X o
    k•g=g→k=1:=by
  letI:=deck X o
  intro fixed
  apply Subtype.ext
  apply mul_right_cancel (b:=g.val)
  exact (congrArg (fun v:sites X o=>v.val) fixed).trans (one_mul g.val).symm

#print axioms convex
#print axioms deck_fibers
end WellNestedWordProblem.MalnormalSpecialQuotients.Development
