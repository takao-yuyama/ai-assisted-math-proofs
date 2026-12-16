import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinMetricMedians
import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinTreeCoordinates

/-! Uniqueness of the median follows coordinate by coordinate.
In a free tree, a point in a segment is determined by the
length of the initial subword. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical

theorem free_initial {T:Type} [DecidableEq T] (x y m:FreeGroup T)
    (between:FreeGroup.norm (x⁻¹*m)+FreeGroup.norm (m⁻¹*y)=FreeGroup.norm (x⁻¹*y)):
    (x⁻¹*y).toWord.take (FreeGroup.norm (x⁻¹*m))=(x⁻¹*m).toWord:=by
  let a:=x⁻¹*m
  let b:=m⁻¹*y
  have sub:List.Sublist (x⁻¹*y).toWord (a.toWord++b.toWord):=by
    simpa only [a,b,mul_assoc,mul_inv_cancel_left] using FreeGroup.toWord_mul_sublist a b
  have size:(x⁻¹*y).toWord.length=(a.toWord++b.toWord).length:=by simpa only [List.length_append,a,b,FreeGroup.norm] using between.symm
  rw [sub.eq_of_length size]
  change (a.toWord++b.toWord).take a.toWord.length=a.toWord
  simp

noncomputable section
variable {L:Type} [Fintype L] (E:L→L→Prop)
theorem coord_symm (a:L) (x y:Artin E):coordDist E a x y=coordDist E a y x:=by
  classical
  unfold coordDist
  rw [←FreeGroup.norm_inv_eq,mul_inv_rev,inv_inv]

theorem point_of_coordinates {m n:Artin E} (eq:∀a,coord E a m=coord E a n):m=n:=by
  classical
  have z:=sum_coordinates E m n
  have each (a:L):coordDist E a m n=0:=by simp [coordDist,eq a]
  simp only [each,Finset.sum_const_zero] at z
  exact inv_mul_eq_one.mp (size_separates E _ z.symm)

theorem unique_median {x y o m n:Artin E} (hm:Joint E x y o m) (hn:Joint E x y o n):m=n:=by
  classical
  apply point_of_coordinates E
  intro a
  have project (p:Artin E) (h:Joint E x y o p):
      (coordDist E a x p+coordDist E a p o=coordDist E a x o) ∧
      (coordDist E a x p+coordDist E a p y=coordDist E a x y) ∧
      (coordDist E a p o+coordDist E a p y=coordDist E a o y):=by
    obtain ⟨xo,xy,oy⟩:=h
    have symm (u v:Artin E):dist E u v=dist E v u:=(wordMetric E).symm _ _
    exact ⟨coordinate_between E x p o (by rw [(wordMetric E).symm x p];exact xo) a,
      coordinate_between E x p y (by rw [(wordMetric E).symm x p,(wordMetric E).symm x y];exact xy) a,
      by simpa only [coord_symm E a o p] using coordinate_between E o p y (by rw [(wordMetric E).symm o p,(wordMetric E).symm o y];exact oy) a⟩
  obtain ⟨mo,my,moy⟩:=project m hm
  obtain ⟨no,ny,noy⟩:=project n hn
  have size:coordDist E a x m=coordDist E a x n:=by omega
  have e:=free_initial (coord E a x) (coord E a y) (coord E a m) my
  have f:=free_initial (coord E a x) (coord E a y) (coord E a n) ny
  change FreeGroup.norm ((coord E a x)⁻¹*coord E a m)=FreeGroup.norm ((coord E a x)⁻¹*coord E a n) at size
  rw [size] at e
  exact mul_left_cancel (FreeGroup.toWord_injective (e.symm.trans f))

theorem median (x y o:Artin E):∃!m,Joint E x y o m:=by
  obtain ⟨m,hm⟩:=median_exists E o x y
  exact ⟨m,hm,fun n hn=>unique_median E hn hm⟩

#print axioms median
end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords
