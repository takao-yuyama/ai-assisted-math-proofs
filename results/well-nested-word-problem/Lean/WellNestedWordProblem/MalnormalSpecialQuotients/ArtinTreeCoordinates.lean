import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWordMetric

/-! Each colour is a genuine free-tree coordinate. The
distance in that coordinate equals the number of letters
of the colour in any shortest word, so on a finite alphabet
the sum of the coordinate distances is the Artin distance. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical
noncomputable section
variable {L:Type} (E:L→L→Prop)
def coord (a:L) (x:Artin E):FreeGroup (Index E a):=(encoding E a x).left
def coordDist (a:L) (x y:Artin E):Nat:=by classical exact FreeGroup.norm ((coord E a x)⁻¹*coord E a y)

theorem coordinate_trace (a:L) (x:Artin E) (w:Word L):
    (coord E a x)⁻¹*coord E a (x*eval E w)=FreeGroup.mk (trace E a (encoding E a x).right w):=by
  rw [read_trace]
  simp [coord,side]

theorem coordinate_count [DecidableEq L] (a:L) (x y:Artin E) (w:Word L) (eq:eval E w=x⁻¹*y) (mw:Minimal E w):
    coordDist E a x y=(w.map Prod.fst).count a:=by
  classical
  have e:x*eval E w=y:=by rw [eq,mul_inv_cancel_left]
  unfold coordDist
  rw [←e,coordinate_trace,FreeGroup.norm,FreeGroup.toWord_mk,
      FreeGroup.isReduced_iff_reduce_eq.mp (reduced E a _ w mw),trace_length]

theorem count_sum [Fintype L] [DecidableEq L] (w:List L):
    ∑a:L,w.count a = w.length:=by
  classical
  induction w with
  | nil=>simp
  | cons d w ih=>
    simp only [List.count_cons,Finset.sum_add_distrib,ih,List.length_cons]
    simp

theorem sum_coordinates [Fintype L] (x y:Artin E):∑a:L,coordDist E a x y=(wordMetric E).d x y:=by
  classical
  obtain ⟨w,eq,mw,len⟩:=geodesic_word E x y
  simp only [coordinate_count E _ x y w eq mw,count_sum,List.length_map,len]

theorem coordinate_triangle (a:L) (x y z:Artin E):coordDist E a x z≤coordDist E a x y+coordDist E a y z:=by
  classical
  unfold coordDist
  simpa only [mul_assoc,mul_inv_cancel_left] using FreeGroup.norm_mul_le ((coord E a x)⁻¹*coord E a y) ((coord E a y)⁻¹*coord E a z)

theorem coordinate_between [Fintype L] (x y z:Artin E)
    (between:(wordMetric E).d x y+(wordMetric E).d y z=(wordMetric E).d x z):
    ∀a,coordDist E a x y+coordDist E a y z=coordDist E a x z:=by
  classical
  have total:∑a:L,(coordDist E a x y+coordDist E a y z)=∑a:L,coordDist E a x z:=by
    rw [Finset.sum_add_distrib,sum_coordinates,sum_coordinates,sum_coordinates,between]
  intro a
  by_contra ne
  have less:(∑b:L,coordDist E b x z)<∑b:L,(coordDist E b x y+coordDist E b y z):=
    Finset.sum_lt_sum (fun b _=>coordinate_triangle E b x y z) ⟨a,Finset.mem_univ _,lt_of_le_of_ne (coordinate_triangle E a x y z) (Ne.symm ne)⟩
  omega

#print axioms sum_coordinates
#print axioms coordinate_between
end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords
