import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinDiamonds
import WNGeometryHexagonIntegral

/-! The signed word metric and its actual shortest
representatives, for the full Artin Cayley graph. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.Geometry
noncomputable section
variable {L:Type} (E:L→L→Prop)

theorem eval_free (w:Word L):PresentedGroup.mk (relators E) (FreeGroup.mk w)=eval E w:=by
  induction w with
  | nil=>rfl
  | cons d w ih=>
    obtain ⟨a,s⟩:=d
    rw [mk_cons,map_mul,ih,cons_eval]
    cases s <;>simp [freeLetter,letter,SquarePaths.signed,gen,PresentedGroup.of]

theorem represents (g:Artin E):∃w:Word L,eval E w=g:=by
  classical
  induction g using PresentedGroup.induction_on with
  | H g=>exact ⟨g.toWord,(eval_free E g.toWord).symm.trans (congrArg _ FreeGroup.mk_toWord)⟩

theorem has_shortest (g:Artin E):∃w:Word L,eval E w=g ∧ Minimal E w:=by
  obtain ⟨u,rfl⟩:=represents E g
  exact shortest E u

def spelling (g:Artin E):Word L:=(has_shortest E g).choose
theorem spelled (g:Artin E):eval E (spelling E g)=g:=(has_shortest E g).choose_spec.1
theorem optimal (g:Artin E):Minimal E (spelling E g):=(has_shortest E g).choose_spec.2
def size (g:Artin E):Nat:=(spelling E g).length

theorem size_le (w:Word L):size E (eval E w)≤w.length:=
  (optimal E _) w (spelled E _).symm

theorem size_eq (w:Word L) (m:Minimal E w):size E (eval E w)=w.length:=
  Nat.le_antisymm (size_le E w) (m _ (spelled E _))

@[simp] theorem size_one:size E 1=0:=Nat.eq_zero_of_le_zero (size_le E [])
theorem size_separates (g:Artin E) (h:size E g=0):g=1:=by
  have n:spelling E g=[]:=List.length_eq_zero_iff.mp h
  rw [←spelled E g,n,nil_eval]

theorem eval_reverse (w:Word L):eval E (FreeGroup.invRev w)=(eval E w)⁻¹:=by
  rw [←eval_free,←FreeGroup.inv_mk,map_inv,eval_free]

theorem size_inv (g:Artin E):size E g⁻¹=size E g:=by
  have one (k:Artin E):size E k⁻¹≤size E k:=by
    have h:=size_le E (FreeGroup.invRev (spelling E k))
    rwa [eval_reverse,spelled,FreeGroup.invRev_length] at h
  exact Nat.le_antisymm (one g) (by simpa using one g⁻¹)

theorem size_mul (g h:Artin E):size E (g*h)≤size E g+size E h:=by
  have le:=size_le E (spelling E g++spelling E h)
  rwa [app_eval,spelled,spelled,List.length_append] at le

def wordMetric:Distance (Artin E) where
  d x y:=size E (x⁻¹*y)
  refl x:=by rw [inv_mul_cancel,size_one]
  symm x y:=by rw [←size_inv,mul_inv_rev,inv_inv]
  triangle x y z:=by simpa using size_mul E (x⁻¹*y) (y⁻¹*z)

theorem geodesic_word (x y:Artin E):∃w:Word L,eval E w=x⁻¹*y ∧ Minimal E w ∧ w.length=(wordMetric E).d x y:=
  ⟨_,spelled E _,optimal E _,rfl⟩

#print axioms geodesic_word
end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords
