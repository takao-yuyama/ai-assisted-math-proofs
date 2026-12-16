import WNGeometryBrokenGeodesic
import WNGeometryBoundaryEnds
import WNPlaneInverse

namespace WellNestedWordProblem.GeodesicPairs
open WellNestedWordProblem.Geometry
open MullerSchupp.CenterGeometry (Marking)
attribute [local instance] WNPlane.projectInstance
variable {H T:Type} [Group H] {b:T→H}

abbrev Sphere (m:Marking b) (D:Nat) := {x:H // (wordDistance m).d 1 x=D}

instance instFiniteSphere (m:Marking b) (D:Nat) : Finite (Sphere m D) := by
  apply Set.Finite.to_subtype
  exact (MullerSchupp.Treewidth.finiteBall m 1 D).finite_toSet.subset fun g (hg:(wordDistance m).d 1 g=D)=>
    MullerSchupp.Treewidth.contains_ball m 1 g D hg.le

def straight (m:Marking b) (D:Nat) (x y:Sphere m D) := (wordDistance m).d 1 (x.val*y.val) = D+D

theorem proper_blocks (m:Marking b) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
    (u:List (Sphere m (2*C+1))) (good:u.IsChain (straight m (2*C+1))) :
    u.length ≤ (wordDistance m).d 1 ((u.map Subtype.val).prod) := by
  classical
  let O := wordDistance m
  let D := 2*C+1
  let p (j:Nat) := ((u.take j).map Subtype.val).prod
  have zero : p 0=1 := rfl
  have step (j:Nat) (hj:j<u.length) : p (j+1)=p j*u[j].val := by
    change ((u.take (j+1)).map Subtype.val).prod = _
    rw [←List.take_concat_get' u j hj,List.map_append,List.prod_append]
    simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]; rfl
  have offset (x y:H) : O.d x (x*y)=O.d 1 y := by
    change m.norm.len (x⁻¹*(x*y))=m.norm.len ((1:H)⁻¹*y)
    simp
  have link (j:Nat) (hj:j<u.length) : O.d (p j) (p (j+1))=D := by
    rw [step j hj,offset]; exact u[j].property
  have turns : BrokenGeodesic.Corners O p (fun _=>0) u.length := by
    intro j hj
    have h := (List.isChain_iff_getElem.mp good) j (by omega)
    rw [link j (by omega),link (j+1) (by omega),step (j+1) (by omega),step j (by omega),mul_assoc,offset]
    exact (show O.d 1 (u[j].val*u[j+1].val)=D+D from h).symm.le
  have gaps : BrokenGeodesic.Gaps O C p (fun _=>0) u.length := by
    intro j hj
    rw [link j hj]
    dsimp [D]; omega
  have progress (j:Nat) (hj:j ≤ u.length) : j ≤ O.d (p 0) (p j) := by
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih =>
      have prev := ih (by omega)
      have grow := BrokenGeodesic.prefix_bound C hyp p _ u.length turns gaps j (by omega)
      rw [link j (by omega)] at grow
      change O.d (p 0) (p j)+(2*C+1) ≤ O.d (p 0) (p (j+1))+0+C at grow
      omega
  have last := progress u.length le_rfl
  rw [zero] at last
  simpa only [p,List.take_length] using last

end WellNestedWordProblem.GeodesicPairs
#print axioms WellNestedWordProblem.GeodesicPairs.proper_blocks
