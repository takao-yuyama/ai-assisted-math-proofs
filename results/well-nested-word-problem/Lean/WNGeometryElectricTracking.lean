import WNGeometryElectricDetour

/-! Uniform tracking of an ordinary geodesic by an electric geodesic
with the same endpoints, proved for two geodesic distances. -/
namespace WellNestedWordProblem.Geometry.ElectricTracking
open WellNestedWordProblem.Geometry.TriangleCore
variable {V:Type} {O D:Distance V}

theorem tracks (og:Geodesic O) (dg:Geodesic D) (C M:Nat) (hyp:Rips.FourPoint O C)
    (contract:∀x y,D.d x y≤O.d x y)
    (unitBound:∀a:Arc O,D.d a.first a.last≤1 → ∀i≤a.n,D.d a.first (a.v i)≤M) :
    ∃R,∀(a:Arc O) (b:Arc D),a.first=b.first → a.last=b.last → ∀i≤a.n,∃j≤b.n,D.d (a.v i) (b.v j)≤R := by
  classical
  obtain ⟨R,uniform⟩ := uniform_of_dyadic (M+4*C) (2*C) 6
  refine ⟨R,?_⟩
  intro a b beginEq endEq i hi
  let f (v:Nat) := distanceTo b (a.v v)
  obtain ⟨u,hu,big⟩ := (Finset.range (a.n+1)).exists_max_image f (by simp)
  have un : u≤a.n := by simpa using hu
  let z := a.v u
  let d := f u
  have bound (j) (hj:j≤a.n) : distanceTo b (a.v j)≤d := big j (Finset.mem_range.mpr (by omega))
  obtain ⟨l,lu,lcap,lcase⟩ := choose_left a contract u (2*d) un
  obtain ⟨r,ur,rn,rcap,rcase⟩ := choose_right a contract u (2*d) un
  obtain ⟨p,pp,left,left0,left1,leftLen,leftOut⟩ := connector dg b z (a.v l) d rfl (bound l (by omega)) (by
    rcases lcase with h|e
    · exact .inl h
    · exact .inr ⟨0,by omega,by subst l; exact beginEq.symm⟩)
  obtain ⟨q,qq,right,right0,right1,rightLen,rightOut⟩ := connector dg b z (a.v r) d rfl (bound r rn) (by
    rcases rcase with h|e
    · exact .inl h
    · exact .inr ⟨b.n,Nat.le_refl _,by subst r; exact endEq.symm⟩)
  obtain ⟨central,middle0,middle1,stays⟩ := arc_piece b p q pp qq
  have midSize : central.n≤6*d := by
    have s := central.endpoints
    rw [middle0,middle1] at s
    have leftEnd := left.endpoints
    rw [left0,left1] at leftEnd
    have rightEnd := right.endpoints
    rw [right0,right1] at rightEnd
    have t := D.triangle (b.v p) (a.v l) z
    have u₁ := D.triangle (b.v p) z (a.v r)
    have u₂ := D.triangle (b.v p) (a.v r) (b.v q)
    rw [D.symm (b.v p) (a.v l),D.symm (a.v l) z] at t
    change D.d z (a.v l)≤2*d at lcap
    change D.d z (a.v r)≤2*d at rcap
    omega
  have far (k) (hk:6*d≤2^k) : d≤M+4*C+2*C*k := by
    let B := M+k*(2*C)
    have use (s:Arc D) (len:s.n≤6*d) (away:∀i≤s.n,d≤D.d z (s.v i)) : Lower O D z d s.first s.last B := by
      exact lower_dyadic og C M hyp contract unitBound z d k s.v s.n (by omega) (arc_length_step s) away
    have first := use left (by omega) leftOut
    rw [left0,left1] at first
    have middle := use central midSize (by
      intro j hj
      obtain ⟨v,hv,e⟩ := stays j hj
      rw [e]; exact lower b z v hv)
    rw [middle0,middle1] at middle
    have last := use right.rev (by change right.n≤6*d; omega) (by
      intro j hj; exact rightOut (right.n-j) (Nat.sub_le ..))
    rw [Arc.rev_first,Arc.rev_last,right1,right0] at last
    have joined := lower_join og hyp contract first middle
    have last' : Lower O D z d (b.v q) (a.v r) (B+2*C) := by
      intro t t0 t1 v hv
      exact (last t t0 t1 v hv).trans (by omega)
    have all := lower_join og hyp contract joined last'
    let sl := subarc a l r (by omega) rn
    have value := all sl (slice_first ..) (slice_last ..) (u-l) (by change u-l≤r-l; omega)
    change d≤D.d z (a.v (l+(u-l))) + _ at value
    rw [Nat.add_sub_of_le lu,show a.v u=z from rfl,D.refl] at value
    dsimp [B] at value
    rw [Nat.mul_comm k (2*C)] at value
    omega
  have distance := uniform d far
  obtain ⟨j,hj,eq⟩ := realize b (a.v i)
  exact ⟨j,hj,eq ▸ (bound i hi).trans distance⟩

#print axioms tracks
end WellNestedWordProblem.Geometry.ElectricTracking
