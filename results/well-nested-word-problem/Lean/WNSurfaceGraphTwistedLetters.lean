import WNSurfaceGraphCrosscapWords
import WNSurfaceGraphReorient
import Mathlib.Data.Fin.Rev
namespace WellNestedWordProblem.SurfaceGraph.Crosscap
open WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Schreier
variable {X J:Type} (π:FreeGroup X→*Side)

def color (p:Lit (Edge Side X)) : Lit X := (p.1.2,twist p.1.1 p.2)
def paint (q:Side) (w:Word X) : Word X := (walk π q w).map color

def half (q:Side) (w:Word X) := match q with
  | .front=>walk π .front w
  | .rear=>inverted (walk π .rear w)

def atHalf (q:Side) (w:Word X) : Fin w.length ≃ Fin (half π q w).length := by
  cases q with
  | front=>exact finCongr (walk_length π _ w).symm
  | rear=>exact Fin.revPerm.trans (finCongr (by simp [half,inverted]))

def readSheet (w:Word X) (i:Fin w.length) : Side :=
  (physical π (after π 1 (w.take i.val)) (w.get i)).1.1
def physicalCode : Lit X × Side ≃ Lit (Edge Side X) where
  toFun z := ((z.2,z.1.1),twist z.2 z.1.2)
  invFun a := ((a.1.2,twist a.1.1 a.2),a.1.1)
  left_inv := by rintro ⟨⟨x,b⟩,q⟩; simp [twice]
  right_inv := by rintro ⟨⟨q,x⟩,b⟩; simp [twice]

private theorem shifted (q:Side) (w:Word X) (i:Fin w.length) :
    (physical π (after π q (w.take i.val)) (w.get i)).1.1=readSheet π w i*q := by
  simp only [physical,after,readSheet,mul_one]
  cases b:(w.get i).2 <;> simp [b,mul_assoc]

theorem half_value (q:Side) (w:Word X) (i:Fin w.length) :
    (half π q w).get (atHalf π q w i) =
      physicalCode ((paint π 1 w).get (Fin.cast (by simp [paint]) i),readSheet π w i*q) := by
  have literal (s:Side) : physical π (after π s (w.take i.val)) (w.get i)=
      ((readSheet π w i*s,(w.get i).1),(w.get i).2) :=
    Prod.ext (Prod.ext (shifted π s w i) rfl) rfl
  have raw (s:Side) : (walk π s w).get (Fin.cast (walk_length π s w).symm i)=
      ((readSheet π w i*s,(w.get i).1),(w.get i).2) := (walk_get π s w i.val i.isLt).trans (literal s)
  have base : (paint π 1 w).get (Fin.cast (by simp [paint]) i)=( (w.get i).1,twist (readSheet π w i) (w.get i).2 ) := by
    calc _=color ((walk π 1 w).get (Fin.cast (walk_length π 1 w).symm i)) := by
             change ((walk π 1 w).map color).get ⟨i.val,_⟩=_
             simp [List.get_eq_getElem]
         _=_ := by rw [raw,mul_one]; rfl
  rw [base]
  cases q with
  | front=>
    rw [show (half π .front w).get (atHalf π .front w i)=(walk π .front w).get (Fin.cast (walk_length π .front w).symm i) from rfl,raw]
    cases readSheet π w i <;> cases (w.get i).2 <;> rfl
  | rear=>
    have back : (half π .rear w).get (atHalf π .rear w i)=flip ((walk π .rear w).get (Fin.cast (walk_length π .rear w).symm i)) := by
      have idx : (atHalf π .rear w i).val=w.length-(i.val+1) := rfl
      simp only [half,inverted,List.get_eq_getElem,List.getElem_map,List.getElem_reverse,idx,Fin.val_cast,walk_length]
      congr 2 <;> omega
    rw [back,raw]; cases readSheet π w i <;> cases (w.get i).2 <;> rfl

end WellNestedWordProblem.SurfaceGraph.Crosscap
