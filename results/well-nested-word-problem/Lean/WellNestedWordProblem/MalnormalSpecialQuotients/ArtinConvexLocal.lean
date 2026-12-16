import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinCoordinateHull

/-! Every convex set of Artin vertices, with its signed Cayley
edges, defines a cubical local map. Its labelled paths between
two vertices realize the corresponding Artin displacement. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinHull
open WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot
variable {L:Type} {E:L→L→Prop}
def Convex (Y:Set (Artin E)):Prop:=∀x∈Y,∀z∈Y,∀m,interval E x m z→m∈Y
def edge (Y:Set (Artin E)) (a:L) (x y:Y):Prop:=y.val=x.val*gen E a
def directed (Y:Set (Artin E)) (s:Bool) (a:L) (x y:Y):Prop:=y.val=x.val*letter E (a,s)

theorem two_distinct (d e:L×Bool) (ne:d.1≠e.1):Minimal E [d,e]:=by
  classical
  apply minimal_of_reduced E 1
  intro a
  obtain ⟨b,s⟩:=d;obtain ⟨c,t⟩:=e
  change b≠c at ne
  by_cases ab:a=b
  · subst a
    simp only [trace,ite_eq_left rfl,ite_eq_right ne]
    exact FreeGroup.IsReduced.singleton
  · by_cases ac:a=c
    · subst a
      simp only [trace,ite_eq_right ab,ite_eq_left rfl]
      exact FreeGroup.IsReduced.singleton
    · simp only [trace,ite_eq_right ab,ite_eq_right ac];exact FreeGroup.IsReduced.nil

theorem carrier_corner (Y:Set (Artin E)) (conv:Convex Y) (a b:L) (ne:a≠b) (adj:E a b) (s t:Bool):
    Corners (directed Y s a) (directed Y t b):=by
  rintro x y z xy xz
  change y.val=x.val*letter E (a,s) at xy
  change z.val=x.val*letter E (b,t) at xz
  let w:=y.val*letter E (b,t)
  have zw:w=z.val*letter E (a,s):=by dsimp [w];rw [xy,xz,mul_assoc,(commutes E a s t b (.inl adj)).eq,←mul_assoc]
  have delta:eval E [(a,!s),(b,t)]=y.val⁻¹*z.val:=by rw [xy,xz,cons_eval,cons_eval,nil_eval,mul_one,signed_inv];group
  have len:dist E y.val z.val=2:=by change size E (y.val⁻¹*z.val)=2;rw [←delta,size_eq E _ (two_distinct _ _ ne)];rfl
  have y1:=step_one E (x:=y.val) (y:=w) ⟨(b,t),rfl⟩
  have z1:=step_one E (x:=w) (y:=z.val) (step_symm E ⟨(a,s),zw⟩)
  exact ⟨⟨w,conv _ y.property _ z.property _ (by unfold interval;omega)⟩,rfl,zw⟩

theorem dir_pos (Y:Set (Artin E)) (a:L):directed Y true a=edge Y a:=rfl

theorem dir_neg (Y:Set (Artin E)) (a:L):directed Y false a=Function.swap (edge Y a):=by
  funext x y;apply propext
  change y.val=x.val*(gen E a)⁻¹ ↔ x.val=y.val*gen E a
  constructor
  · intro eq;rw [eq,inv_mul_cancel_right]
  · intro eq;rw [eq,mul_inv_cancel_right]

def local_ (Y:Set (Artin E)) (conv:Convex Y) (ir:∀a,¬E a a):Local E Y where
  edge:=edge Y
  injective_edges a:=⟨fun h k=>Subtype.ext (h.trans k.symm),fun h k=>Subtype.ext (mul_right_cancel (h.symm.trans k))⟩
  corners a b adj:=by
    have cond:a≠b:=fun h=>ir b (h ▸ adj)
    exact ⟨carrier_corner Y conv a b cond adj true true,
      (dir_neg Y a) ▸ carrier_corner Y conv a b cond adj false true,
      (dir_neg Y b) ▸ carrier_corner Y conv a b cond adj true false,
      (dir_neg Y b) ▸ (dir_neg Y a) ▸ carrier_corner Y conv a b cond adj false false⟩

theorem connected (Y:Set (Artin E)) (conv:Convex Y) (ir:∀a,¬E a a) (x y:Y):
    ∃g,Path (local_ Y conv ir) x g y:=by
  have connect (n:Nat) (x:Y) (ht:dist E x.val y.val=n):∃g,Path (local_ Y conv ir) x g y:=by
    induction n using Nat.strong_induction_on generalizing x with
    | h n ih=>
      by_cases eq:x=y
      · subst y;exact ⟨1,.nil x⟩
      obtain ⟨z,⟨⟨a,s⟩,edge_⟩,lo⟩:=towards E x.val y.val (fun e=>eq (Subtype.ext e))
      have unit:=step_one E (x:=x.val) (y:=z) ⟨(a,s),edge_⟩
      have hz:z∈Y:=conv _ x.property _ y.property z (by unfold interval;omega)
      obtain ⟨g,p⟩:=ih (dist E z y.val) (by omega) ⟨z,hz⟩ rfl
      cases s with
      | true=>exact ⟨_,(Path.forward a edge_).append p⟩
      | false=>
        have backward:edge Y a ⟨z,hz⟩ x:=by change x.val=z*gen E a;rw [edge_];exact (inv_mul_cancel_right ..).symm
        exact ⟨_,(Path.backward a backward).append p⟩
  exact connect _ x rfl

#print axioms local_
#print axioms connected
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinHull
