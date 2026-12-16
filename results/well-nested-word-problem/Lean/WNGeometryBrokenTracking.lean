import WNGeometryBrokenGeodesic
import WNGeometrySlimFourPoint

/-! Geodesics between the endpoints of a sequence of bounded links
with bounded excess stay uniformly close to its vertices. -/
namespace WellNestedWordProblem.Geometry.BrokenGeodesic
open WellNestedWordProblem.Geometry.TriangleCore
variable {V : Type} {D : Distance V}

theorem geodesic_near_nodes (C : Nat) (hyp : Rips.FourPoint D C) (a : Arc D)
    (p : Nat→V) (n M E : Nat) (h0 : p 0=a.first) (hn : p n=a.last)
    (step : ∀i,i<n → D.d (p i) (p (i+1))≤M)
    (excess : ∀i,i≤n → D.d a.first (p i)+D.d (p i) a.last≤a.n+E)
    (t : Nat) (ht : t≤a.n) : ∃i≤n,D.d (a.v t) (p i)≤M+E+C := by
  classical
  let far (i:Nat) := t≤D.d a.first (p i)
  have ex : ∃i,far i := ⟨n,by simpa [far,hn,a.endpoints] using ht⟩
  let i := Nat.find ex
  have ii : i≤n := Nat.find_min' ex (by simpa [far,hn,a.endpoints] using ht)
  have low : t≤D.d a.first (p i) := Nat.find_spec ex
  have high : D.d a.first (p i)≤t+M := by
    cases eq : i with
    | zero => rw [h0,D.refl]; omega
    | succ j =>
      have less : j < i := by omega
      have before : ¬far j := Nat.find_min ex less
      change ¬t≤D.d a.first (p j) at before
      have e := step j (by omega)
      have tri := D.triangle a.first (p j) (p (j+1))
      omega
  have four := hyp (a.v t) (p i) a.first a.last
  rw [a.endpoints,D.symm (a.v t) a.first,a.from_first t ht,a.to_last t ht] at four
  have epi := excess i ii
  exact ⟨i,ii,by omega⟩

/-- Applied to a broken geodesic, the bound is independent of the number
of links. The corner bounds can vary along it. -/
theorem tracks (C : Nat) (hyp : Rips.FourPoint D C) (a : Arc D) (p : Nat→V)
    (b : Nat→Nat) (n M K : Nat) (h0 : p 0=a.first) (hn : p n=a.last)
    (step : ∀i,i<n → D.d (p i) (p (i+1))≤M) (cap : ∀i,i≤n → b i≤K)
    (turns : Corners D p b n) (long : Gaps D C p b n) (t) (ht:t≤a.n) :
    ∃i≤n,D.d (a.v t) (p i)≤M+(K+2*C)+C := by
  apply geodesic_near_nodes C hyp a p n M (K+2*C) h0 hn step _ t ht
  intro i hi
  cases i with
  | zero => rw [h0,D.refl,a.endpoints]; omega
  | succ i =>
    have e := interior_excess C hyp p b n turns long i (by omega)
    rw [h0,hn,a.endpoints] at e
    have c := cap (i+1) hi
    omega

#print axioms tracks
end WellNestedWordProblem.Geometry.BrokenGeodesic
