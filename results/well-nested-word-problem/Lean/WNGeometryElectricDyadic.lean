import WNGeometryPolygonTracking
import Mathlib.Tactic.Linarith

/-! Binary subdivision bounds how far an ordinary geodesic can lie from
a path of a given electric length. Only slim ordinary triangles,
contraction, and bounded ordinary arcs over electric unit steps enter. -/
namespace WellNestedWordProblem.Geometry.ElectricTracking
open WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex
variable {V : Type} {O D : Distance V}

def Lower (O D : Distance V) (z:V) (d:Nat) (x y:V) (loss:Nat) :=
  ∀a:Arc O,a.first=x → a.last=y → ∀i≤a.n,d≤D.d z (a.v i)+loss

theorem lower_join (geo:Geodesic O) {C:Nat} (hyp:Rips.FourPoint O C) (contract:∀x y,D.d x y≤O.d x y)
    {z x y w:V} {d B:Nat} (one:Lower O D z d x y B) (two:Lower O D z d y w B) :
    Lower O D z d x w (B+2*C) := by
  intro a a0 a1 i hi
  obtain ⟨b,b0,b1,_⟩ := geo x y
  obtain ⟨c,c0,c1,_⟩ := geo y w
  have h := triangle_near C hyp a b c.rev (a0.trans b0.symm) (by rw [a1,Arc.rev_first,c1]) (by rw [b1,Arc.rev_last,c0]) i hi
  rcases h with ⟨j,hj,near⟩|⟨j,hj,near⟩
  · have v := one b b0 b1 j hj
    have q := contract (a.v i) (b.v j)
    have tr := D.triangle z (a.v i) (b.v j)
    omega
  · have v := two c c0 c1 (c.n-j) (Nat.sub_le ..)
    change O.d (a.v i) (c.v (c.n-j))≤2*C at near
    have q := contract (a.v i) (c.v (c.n-j))
    have tr := D.triangle z (a.v i) (c.v (c.n-j))
    omega

/-- The electric length bound is dyadic; each subdivision only loses one
ordinary-triangle constant. -/
theorem lower_dyadic (geo:Geodesic O) (C M:Nat) (hyp:Rips.FourPoint O C)
    (contract:∀x y,D.d x y≤O.d x y)
    (unitBound:∀a:Arc O,D.d a.first a.last≤1 → ∀i≤a.n,D.d a.first (a.v i)≤M)
    (z:V) (d k:Nat) (p:Nat→V) (n:Nat) (span:n≤2^k)
    (step:∀i,i<n → D.d (p i) (p (i+1))≤1) (away:∀i,i≤n → d≤D.d z (p i)) :
    Lower O D z d (p 0) (p n) (M+k*(2*C)) := by
  induction k generalizing n p with
  | zero =>
    intro a a0 a1 i hi
    have short : D.d (p 0) (p n)≤1 := by
      have le:n≤1 := by simpa using span
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp le with rfl|rfl
      · rw [D.refl]; omega
      · exact step 0 (by omega)
    have near := unitBound a (a0 ▸ a1 ▸ short) i hi
    rw [a0,D.symm] at near
    have tr := D.triangle z (a.v i) (p 0)
    have q := away 0 (by omega)
    omega
  | succ k ih =>
    let h := min n (2^k)
    have hn : h≤n := Nat.min_le_left .. 
    have hk : h≤2^k := Nat.min_le_right ..
    have rem : n-h≤2^k := by rw [pow_succ] at span; dsimp [h]; omega
    let q (i:Nat) := p (h+i)
    have a := ih p h hk (fun i hi=>step i (by omega)) (fun i hi=>away i (by omega))
    have b := ih q (n-h) rem (fun i hi=>step _ (by omega)) (fun i hi=>away _ (by omega))
    have b' : Lower O D z d (p h) (p n) (M+k*(2*C)) := by simpa [q,Nat.add_sub_of_le hn] using b
    simpa only [Nat.succ_mul,Nat.add_assoc] using lower_join geo hyp contract a b'

/-- A linear bound in the dyadic exponent of a detour yields an
absolute bound on its distance from the chosen point. -/
theorem uniform_of_dyadic (a b c:Nat) :
    ∃R,∀d:Nat,(∀k,c*d≤2^k → d≤a+b*k) → d≤R := by
  let t := c*(a+b)+c*b+10
  refine ⟨a+b*(t+5),?_⟩
  intro d test
  have ex : ∃k:Nat,c*d≤2^k := ⟨c*d,(Nat.lt_two_pow_self).le⟩
  let k := Nat.find ex
  have value := test k (Nat.find_spec ex)
  suffices bound : k≤t+5 by exact value.trans (Nat.add_le_add_left (Nat.mul_le_mul_left b bound) a)
  by_contra! big
  have sq (k:Nat) : (k+4)^2≤2^(k+4) := by
    induction k with
    | zero => decide
    | succ k ih =>
      have e : 2^(k+1+4)=2^(k+4)*2 := by rw [show k+1+4=k+4+1 by omega,pow_succ]
      rw [e]
      calc (k+1+4)^2 ≤ (k+4)^2*2 := by nlinarith only [Nat.zero_le k,Nat.zero_le (k*k)]
           _ ≤ 2^(k+4)*2 := Nat.mul_le_mul_right _ ih
  have enough : 4≤k-1 := by omega
  have square := sq (k-1-4)
  rw [Nat.sub_add_cancel enough] at square
  have below := Nat.find_min ex (show k-1<k by omega)
  have pred : k=(k-1)+1 := by omega
  have linear : c*d≤c*(a+b*k) := Nat.mul_le_mul_left _ value
  let u := k-1
  have uv : k=u+1 := pred
  have growth : u^2<c*(a+b*(u+1)) := by
    change u^2≤2^u at square
    have e : 2^u<c*d := Nat.lt_of_not_ge below
    rw [uv] at linear
    exact (square.trans_lt e).trans_le linear
  have lower : c*b+1≤u := by dsimp [t,u] at *; omega
  have gt : c*(a+b)<u := by dsimp [t,u] at *; omega
  have large := Nat.mul_le_mul_right u lower
  nlinarith

#print axioms lower_dyadic
#print axioms uniform_of_dyadic
end WellNestedWordProblem.Geometry.ElectricTracking
