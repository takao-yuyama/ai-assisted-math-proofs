import WNGeometryElectricRayEscape

/-! Based geodesic rays in the ordinary word metric, and their usual
equivalence by bounded synchronous distance. In a four-point space
asymptotic rays based at the same origin are uniformly close. -/
namespace WellNestedWordProblem.Geometry.RayBoundary
open WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex
variable {X:Type} {D:Distance X} {o:X}

structure Ray (D:Distance X) (o:X) where
  pt : Nat→X
  start : pt 0=o
  iso : ∀i j,i ≤ j → D.d (pt i) (pt j)=j-i

def Ray.seg (r:Ray D o) (n:Nat) : Arc D := ⟨n,r.pt,fun i j ij _=>r.iso i j ij⟩

theorem Ray.rad (r:Ray D o) (n:Nat) : D.d o (r.pt n)=n := by simpa [r.start] using r.iso 0 n (Nat.zero_le _)

def Same (r s:Ray D o) := ∃K:Nat,∀i,D.d (r.pt i) (s.pt i) ≤ K

def equivalence (D:Distance X) (o:X) : Setoid (Ray D o) where
  r := Same
  iseqv := {
    refl := fun r=>⟨0,fun i=>(D.refl (r.pt i)).le⟩
    symm := by rintro r s ⟨K,h⟩; exact ⟨K,fun i=>(D.symm (s.pt i) (r.pt i)).le.trans (h i)⟩
    trans := by rintro r s t ⟨K,h⟩ ⟨L,k⟩; exact ⟨K+L,fun i=>(D.triangle ..).trans (Nat.add_le_add (h i) (k i))⟩ }

def Boundary (D:Distance X) (o:X) := Quotient (equivalence D o)
def point (r:Ray D o) : Boundary D o := Quotient.mk (equivalence D o) r

theorem same_of_arbitrarily_close (C:Nat) (hyp:Rips.FourPoint D C) (r s:Ray D o) (K:Nat)
    (far:∀n:Nat,∃i j,n ≤ i ∧ n ≤ j ∧ D.d (r.pt i) (s.pt j) ≤ K) : ∀t,D.d (r.pt t) (s.pt t) ≤ 2*C := by
  intro t
  obtain ⟨i,j,ti,tj,dist⟩ := far (t+K)
  exact fellow hyp (r.seg i) (s.seg j) (r.start.trans s.start.symm) t (by change t ≤ i; omega)
    (by change t ≤ j; omega) (by change 2*t+D.d (r.pt i) (s.pt j) ≤ i+j; omega)

theorem uniform_same (C:Nat) (hyp:Rips.FourPoint D C) (r s:Ray D o) (eq:Same r s) :
    ∀t,D.d (r.pt t) (s.pt t) ≤ 2*C := by
  obtain ⟨K,near⟩ := eq
  exact same_of_arbitrarily_close C hyp r s K (fun n=>⟨n,n,le_rfl,le_rfl,near n⟩)

end WellNestedWordProblem.Geometry.RayBoundary
