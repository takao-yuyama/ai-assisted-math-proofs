import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinSquareMetric

/-! A median exists for each triple of Artin vertices. We move
one vertex simultaneously towards the other two. The descending
square guarantees such an edge unless that vertex is already
between them. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.Geometry
noncomputable section
variable {L:Type} (E:L→L→Prop)
abbrev dist:= (wordMetric E).d

theorem step_one {x y:Artin E} (xy:Step E x y):dist E x y=1:=by
  have h:=neighbor_levels E y x y xy
  rw [(wordMetric E).refl] at h
  change dist E x y+1=0 ∨ 0+1=dist E x y at h
  omega

theorem towards (x y:Artin E) (ne:x≠y):∃z,Step E x z ∧ dist E z y+1=dist E x y:=by
  obtain ⟨w,eq,mw,len⟩:=geodesic_word E x y
  cases w with
  | nil=>
    have e:x=y:=(inv_mul_eq_one.mp (eq.symm.trans (nil_eval E)))
    exact (ne e).elim
  | cons d w=>
    refine ⟨x*letter E d,⟨d,rfl⟩,?_⟩
    have local_:eval E w=(x*letter E d)⁻¹*y:=by
      rw [cons_eval] at eq
      rw [mul_inv_rev,mul_assoc,←eq,inv_mul_cancel_left]
    change size E ((x*letter E d)⁻¹*y)+1=_
    rw [←local_,size_eq E w (tail_minimal E mw)]
    exact len

def Joint (x y o m:Artin E):Prop:=
  dist E m x+dist E m o=dist E x o ∧ dist E m x+dist E m y=dist E y x ∧ dist E m o+dist E m y=dist E y o

theorem median_exists (o x y:Artin E):∃m,Joint E x y o m:=by
  classical
  let D:=wordMetric E
  have rev (a b:Artin E):dist E a b=dist E b a:=D.symm _ _
  have tri (a b c:Artin E):dist E a c≤dist E a b+dist E b c:=D.triangle _ _ _
  have zero (a:Artin E):dist E a a=0:=D.refl _
  have result (n:Nat) (y:Artin E) (hn:dist E y o=n):∃m,Joint E x y o m:=by
    induction n using Nat.strong_induction_on generalizing y with
    | h n ih=>
      by_cases done:dist E y x+dist E y o=dist E x o
      · exact ⟨y,done,by rw [zero,Nat.add_zero],by rw [zero,Nat.add_zero]⟩
      have yne:y≠o:=by rintro rfl;exact done (by rw [zero,Nat.add_zero,rev])
      obtain ⟨p,yp,lo⟩:=towards E y o yne
      have prev (z:Artin E) (yz:Step E y z) (low:dist E z o+1=dist E y o)
          (down:dist E z x+1=dist E y x):∃m,Joint E x y o m:=by
        obtain ⟨m,mx,xy,oy⟩:=ih (dist E z o) (by omega) z rfl
        obtain unit:=step_one E (step_symm E yz)
        have a:=tri m z y;have b:=tri y m o;rw [rev y m] at b
        exact ⟨m,mx,by omega,by omega⟩
      rcases neighbor_levels E x y p yp with up|down
      · obtain ⟨m,mx,mpx,mpo⟩:=ih (dist E p o) (by omega) p rfl
        by_cases pm:p=m
        · subst m;exact (done (by change dist E y x+1=dist E p x at up;omega)).elim
        obtain ⟨q,pq,qm⟩:=towards E p m pm
        have one:=step_one E (step_symm E pq)
        have qx:=tri q m x;have qo:=tri q m o
        rw [rev q m] at qx qo
        rw [rev q m,rev p m] at qm
        have a:=tri p q x;have b:=tri p q o
        rw [rev p q] at a b
        have px:dist E q x+1=dist E p x:=by omega
        have po:dist E q o+1=dist E p o:=by omega
        have different:y≠q:=by rintro rfl;omega
        obtain ⟨k,yk,qk,kx⟩:=lower_corner E x p y q (step_symm E yp) pq different up px
        have kk:=tri k q o;rw [step_one E (step_symm E qk)] at kk
        have yy:=tri y k o;rw [step_one E yk] at yy
        exact prev k yk (by omega) kx
      · exact prev p yp lo down
  exact result _ y rfl

#print axioms median_exists
end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords
