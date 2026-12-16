import WNGeometryOppositePole
import WNGeometryHalfspaces

/-! A signed pair of shadows is enough to make the corresponding
infinite cyclic subgroup quasiconvex in the ordinary word metric. -/
namespace WellNestedWordProblem.Geometry.RayBoundary
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.Walls.Product
attribute [local instance] Electric.Combing.toGroup
variable {G T:Type} [GroupLaw G] {ev:T→G}

private theorem ray_powers (m:Marking ev) {h:G} (inj:Function.Injective (fun k:Int=>h^k)) (r:Ray (wordDistance m) (1:G))
    (W:Nat) (near:∀n,(wordDistance m).d (r.pt (powerLength m h n)) (h^n)≤W) (t:Nat) :
    ∃n:Nat,(wordDistance m).d (r.pt t) (h^n)≤powerLength m h 1+W := by
  classical
  obtain ⟨j,reach⟩:=powers_diverge m inj t
  have found:∃n:Nat,t≤powerLength m h n := ⟨j,reach j le_rfl⟩
  let n:=Nat.find found
  have past:t≤powerLength m h n:=Nat.find_spec found
  have gap:powerLength m h n≤t+powerLength m h 1 := by
    by_cases h0:n=0
    · rw [h0]; simp only [powerLength,pow_zero,(wordDistance m).refl]; omega
    · obtain ⟨a,ha⟩:=Nat.exists_eq_succ_of_ne_zero h0
      have small:powerLength m h a<t := by
        by_contra! high; have bad:=Nat.find_min' found high; change n≤a at bad; omega
      rw [ha]; exact (power_subadd m h a 1).trans (Nat.add_le_add_right small.le _)
  have path:=r.iso t (powerLength m h n) past
  have first:(wordDistance m).d (r.pt t) (r.pt (powerLength m h n))≤powerLength m h 1 := by rw [path]; omega
  exact ⟨n,((wordDistance m).triangle ..).trans (Nat.add_le_add first (near n))⟩

private theorem positive_segments (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
    {h:G} (inj:Function.Injective (fun k:Int=>h^k)) (r:Ray (wordDistance m) (1:G)) (pos:Shadows m r (fun n=>h^n)) :
    ∃Q:Nat,∀n:Nat,∀a:Arc (wordDistance m),a.first=1 → a.last=h^n → ∀i≤a.n,
      ∃v∈Subgroup.zpowers h,(wordDistance m).d (a.v i) v≤Q := by
  let O:=wordDistance m
  obtain ⟨W,tracks⟩:=shadow_at_radius m r _ pos
  refine ⟨3*W+C+(powerLength m h 1+W),?_⟩
  intro n a first last i hi
  let b:=r.seg (powerLength m h n)
  have a0:O.d a.first b.first≤W := by change O.d a.first (r.pt 0)≤W; rw [first,r.start,O.refl]; omega
  have aN:O.d a.last b.last≤W := by change O.d a.last (r.pt (powerLength m h n))≤W; rw [last,O.symm]; exact tracks n
  obtain ⟨j,_,link⟩:=close_arcs C hyp a b W a0 aN i hi
  obtain ⟨k,near⟩:=ray_powers m inj r W tracks j
  exact ⟨h^k,(Subgroup.zpowers h).pow_mem (Subgroup.mem_zpowers _) _,(O.triangle _ (b.v j) _).trans (Nat.add_le_add link near)⟩

theorem cyclic_quasiconvex (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
    {h:G} (inj:Function.Injective (fun k:Int=>h^k)) {p q:Boundary (wordDistance m) (1:G)}
    (pos:Shadows m (repr p) (fun n=>h^n)) (neg:Shadows m (repr q) (fun n=>h⁻¹^n)) :
    ∃Q:Nat,IsQuasiconvex m (Subgroup.zpowers h) Q := by
  let O:=wordDistance m
  have ii:Function.Injective (fun k:Int=>h⁻¹^k) := by intro a b e; exact inj (by simpa using e)
  obtain ⟨Q,up⟩:=positive_segments m C hyp inj (repr p) pos
  obtain ⟨R,down⟩:=positive_segments m C hyp ii (repr q) neg
  let H:=Subgroup.zpowers h
  refine ⟨max Q R,?_⟩; intro a start finish i hi
  let b:=translateArc m a.first⁻¹ a
  have b0:b.first=1 := inv_mul_cancel _
  have mem:b.last∈H := H.mul_mem (H.inv_mem start) finish
  obtain ⟨z,eq⟩:=Subgroup.mem_zpowers_iff.mp mem
  have mid:∃v∈H,O.d (b.v i) v≤max Q R := by
    cases z with
    | ofNat k =>
      obtain ⟨v,vm,close⟩:=up k b b0 (by simpa using eq.symm) i hi
      exact ⟨v,vm,close.trans (Nat.le_max_left ..)⟩
    | negSucc k =>
      obtain ⟨v,vm,close⟩:=down (k+1) b b0 (by simpa only [zpow_negSucc,inv_pow] using eq.symm) i hi
      exact ⟨v,by simpa [H] using vm,close.trans (Nat.le_max_right ..)⟩
  obtain ⟨v,vm,dist⟩:=mid
  refine ⟨a.first*v,H.mul_mem start vm,?_⟩
  have d:=translated m a.first (b.v i) v
  change O.d (a.first*(a.first⁻¹*a.v i)) (a.first*v)=O.d (b.v i) v at d
  simpa only [mul_inv_cancel_left] using d.le.trans dist

#print axioms cyclic_quasiconvex
end WellNestedWordProblem.Geometry.RayBoundary
