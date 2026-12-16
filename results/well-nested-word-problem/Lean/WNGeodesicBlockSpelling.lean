import WNGeodesicBlockGrowth
import Mathlib.Data.List.ChainOfFn

namespace WellNestedWordProblem.GeodesicPairs
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore
attribute [local instance] WNPlane.projectInstance
variable {H T:Type} [Group H] {b:T→H}

private theorem telescopes (v:Nat→H) (n:Nat) :
    (List.ofFn (fun j:Fin n=>(v j.val)⁻¹*v (j.val+1))).prod=(v 0)⁻¹*v n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ',List.concat_eq_append,List.prod_append]
    simp only [Fin.val_castSucc,Fin.val_last,List.prod_cons,List.prod_nil,mul_one,ih]
    group

theorem block_spelling (m:Marking b) (D:Nat) (positive:0<D) (x:H) :
    ∃(u:List (Sphere m D)) (t:H),u.IsChain (straight m D) ∧
      ((u.map Subtype.val).prod)*t=x ∧ (wordDistance m).d 1 t < D ∧
      (wordDistance m).d 1 x ≤ D*(u.length+1) := by
  classical
  let O := wordDistance m
  obtain ⟨a,start,finish,len⟩ := OrdinaryHyperbolicity.geodesic m 1 x
  let n := a.n/D
  let v (j:Nat) := a.v (j*D)
  have bound : n*D ≤ a.n := Nat.div_mul_le_self _ _
  have rem : a.n < n*D+D := by
    have h := Nat.mod_lt a.n positive
    have z := Nat.mod_add_div a.n D
    dsimp [n]; rw [Nat.mul_comm D _] at z; omega
  have diff (y z:H) : O.d 1 (y⁻¹*z)=O.d y z := by
    change m.norm.len ((1:H)⁻¹*(y⁻¹*z))=m.norm.len (y⁻¹*z); simp
  have edgeSize (i:Fin n) : O.d 1 ((v i.val)⁻¹*v (i.val+1))=D := by
    rw [diff]
    apply (a.iso _ _ (Nat.mul_le_mul_right _ (Nat.le_succ _)) ((Nat.mul_le_mul_right D i.isLt).trans bound)).trans
    rw [Nat.succ_mul]; omega
  let step (i:Fin n) : Sphere m D := ⟨_,edgeSize i⟩
  let t := (v n)⁻¹*x
  refine ⟨List.ofFn step,t,?_,?_,?_,?_⟩
  · rw [List.isChain_iff_getElem]
    intro j hj
    simp only [List.length_ofFn] at hj
    simp only [List.getElem_ofFn]
    change O.d 1 (((v j)⁻¹*v (j+1))*((v (j+1))⁻¹*v (j+2)))=D+D
    rw [show (v j)⁻¹*v (j+1)*((v (j+1))⁻¹*v (j+2))=(v j)⁻¹*v (j+2) by group,diff]
    change O.d (a.v (j*D)) (a.v ((j+2)*D))=D+D
    rw [a.iso _ _ (Nat.mul_le_mul_right _ (by omega)) ((Nat.mul_le_mul_right D (by omega : j+2 ≤ n)).trans bound),Nat.add_mul]
    omega
  · rw [List.map_ofFn]
    change (List.ofFn (fun j:Fin n=>(v j.val)⁻¹*v (j.val+1))).prod * ((v n)⁻¹*x)=x
    rw [telescopes]
    have zero : v 0=1 := by simpa [v,Arc.first] using start
    rw [zero]; group
  · dsimp only [t]; rw [diff]
    change O.d (a.v (n*D)) x < D
    rw [←finish,a.to_last _ bound]; omega
  · rw [List.length_ofFn,←len,Nat.mul_add,Nat.mul_one,Nat.mul_comm D n]
    exact rem.le

end WellNestedWordProblem.GeodesicPairs
#print axioms WellNestedWordProblem.GeodesicPairs.block_spelling
