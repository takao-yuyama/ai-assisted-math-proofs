import WNGeometryBrokenGeodesic
import WNGeometryPolygonTracking

/-! For the alternating short-cut path, every additional link
increases the distance to its origin. Along a finite chain,
joining geodesics remain near the union of its carriers. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.BrokenGeodesic
variable {V:Type} {D:Distance V}

def interleave (p q:Nat→V) (j:Nat):V:=if j%2=0 then p (j/2) else q (j/2)

theorem at_even (p q:Nat→V) (i:Nat):interleave p q (2*i)=p i:=by simp [interleave]
theorem at_odd (p q:Nat→V) (i:Nat):interleave p q (2*i+1)=q i:=by
  simp [interleave,show (2*i+1)/2=i by omega]

structure Links (D:Distance V) (C:Nat) (p q:Nat→V) (n:Nat):Prop where
  spans:∀i,i<n→3*C < D.d (p i) (q i)
  joins:∀i,i+1<n→3*C < D.d (q i) (p (i+1))
  atLast:∀i,i+1<n→D.d (p i) (q i)+D.d (q i) (p (i+1))≤D.d (p i) (p (i+1))+C
  atFirst:∀i,i+1<n→D.d (q i) (p (i+1))+D.d (p (i+1)) (q (i+1))≤D.d (q i) (q (i+1))+C

theorem estimates (p q:Nat→V) (C n:Nat) (h:Links D C p q n):
    let v:=interleave p q
    let k:=2*n-1
    Corners D v (fun _=>C) k ∧ (∀i,i<k→3*C<D.d (v i) (v (i+1))):=by
  intro v k
  constructor
  · intro j cap
    let i:=j/2
    rcases Nat.mod_two_eq_zero_or_one j with even|odd
    · have e:j=2*i:=by dsimp [i]; omega
      have f:j+1=2*i+1:=by omega
      have g:j+2=2*(i+1):=by omega
      change D.d (v j) (v (j+1))+D.d (v (j+1)) (v (j+2))≤D.d (v j) (v (j+2))+C
      rw [f,g,e]; simpa only [v,at_even,at_odd] using h.atLast i (by dsimp [k] at cap; omega)
    · have e:j=2*i+1:=by dsimp [i]; omega
      have f:j+1=2*(i+1):=by omega
      have g:j+2=2*(i+1)+1:=by omega
      change D.d (v j) (v (j+1))+D.d (v (j+1)) (v (j+2))≤D.d (v j) (v (j+2))+C
      rw [f,g,e]; simpa only [v,at_odd,at_even] using h.atFirst i (by dsimp [k] at cap; omega)
  · intro j cap
    let i:=j/2
    rcases Nat.mod_two_eq_zero_or_one j with even|odd
    · have e:j=2*i:=by dsimp [i]; omega
      rw [e]; simpa only [v,at_even,at_odd] using h.spans i (by dsimp [k] at cap; omega)
    · have e:j=2*i+1:=by dsimp [i]; omega
      have f:j+1=2*(i+1):=by omega
      rw [f,e]; simpa only [v,at_odd,at_even] using h.joins i (by dsimp [k] at cap; omega)

theorem progress (C n:Nat) (hyp:Rips.FourPoint D C) (p q:Nat→V) (h:Links D C p q n) (i:Nat) (valid:i≤2*n-1):
    i≤D.d (interleave p q 0) (interleave p q i):=by
  let v:=interleave p q
  obtain ⟨turn,long⟩:=estimates p q C n h
  have gaps:Gaps D C v (fun _=>C) (2*n-1):=fun i hi=>by have :=long i hi; dsimp only [v] at *; omega
  induction i with
  | zero=>exact Nat.zero_le _
  | succ i ih=>
    have cap:i<2*n-1:=by omega
    have step:=prefix_bound C hyp v (fun _=>C) (2*n-1) turn gaps i cap
    have gap:=long i cap
    have prev:=ih cap.le
    change _≤D.d (v 0) (v (i+1))
    change i≤D.d (v 0) (v i) at prev
    change 3*C<D.d (v i) (v (i+1)) at gap
    omega

#print axioms progress
end WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts

