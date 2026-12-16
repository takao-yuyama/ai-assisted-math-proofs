import WNGeometryElectricTracking
import WNGeometrySlimFourPoint
import WNGeometryPolygonTracking

/-! Hyperbolicity passes to a contracted geodesic metric whenever an
ordinary geodesic across each electric edge has bounded electric
diameter. This applies to electrification along quasiconvex cosets. -/
namespace WellNestedWordProblem.CubicalGeometry.Coning
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.ElectricTracking
variable {V : Type} {O D : Distance V}

theorem reverse_tracks (contract : ∀ x y, D.d x y ≤ O.d x y) (R : Nat)
    (a : Arc O) (b : Arc D) (start : a.first = b.first) (finish : a.last = b.last)
    (track : ∀ i ≤ a.n, ∃ k ≤ b.n, D.d (a.v i) (b.v k) ≤ R) :
    ∀ j ≤ b.n, ∃ i ≤ a.n, D.d (b.v j) (a.v i) ≤ 2*R := by
  intro j hj
  let f (i : Nat) := D.d b.first (a.v i)
  have f0 : f 0 = 0 := by change D.d b.first a.first = 0; rw [start,D.refl]
  have step (i) (lt : i < a.n) : f (i+1) ≤ f i + 1 := by
    have small := contract (a.v i) (a.v (i+1))
    rw [a.iso _ _ (by omega) (by omega)] at small
    have t := D.triangle b.first (a.v i) (a.v (i+1))
    dsimp [f]; omega
  have end_ : f a.n = b.n := by change D.d b.first a.last = b.n; rw [finish,b.endpoints]
  obtain ⟨i,hi,small,large⟩ := cut_index f j a.n f0 step
  have at_ : f i = j := by
    rcases large with le|rfl <;> omega
  obtain ⟨k,hk,close⟩ := track i hi
  refine ⟨i,hi,?_⟩
  have p := D.triangle b.first (a.v i) (b.v k)
  have q := D.triangle b.first (b.v k) (a.v i)
  have loc : D.d b.first (a.v i) = j := at_
  rw [loc,b.from_first k hk] at p q
  rw [D.symm (b.v k) (a.v i)] at q
  have cap := D.triangle (b.v j) (b.v k) (a.v i)
  rw [D.symm (b.v k) (a.v i)] at cap
  by_cases before_ : j ≤ k
  · rw [b.iso _ _ before_ hk] at cap; omega
  · rw [D.symm (b.v j) (b.v k),b.iso _ _ (by omega) hj] at cap; omega

theorem four_point (og : Geodesic O) (dg : Geodesic D) (C M : Nat) (hyp : Rips.FourPoint O C)
    (contract : ∀ x y, D.d x y ≤ O.d x y)
    (short : ∀ a : Arc O, D.d a.first a.last ≤ 1 → ∀ i ≤ a.n, D.d a.first (a.v i) ≤ M) :
    ∃ K, Rips.FourPoint D K := by
  obtain ⟨R,track⟩ := tracks og dg C M hyp contract short
  refine ⟨_,four_point_of_slim dg (3*R+2*C) ?_⟩
  intro a b c root end1 end2 i hi
  obtain ⟨p,p0,p1,_⟩ := og a.first a.last
  obtain ⟨q,q0,q1,_⟩ := og b.first b.last
  obtain ⟨r,r0,r1,_⟩ := og c.first c.last
  obtain ⟨j,hj,near⟩ := reverse_tracks contract R p a p0 p1 (track p a p0 p1) i hi
  rcases triangle_near C hyp p q r (p0.trans (root.trans q0.symm)) (p1.trans (end1.trans r0.symm))
    (q1.trans (end2.trans r1.symm)) j hj with ⟨k,hk,close⟩|⟨k,hk,close⟩
  · obtain ⟨k',hk',last⟩ := track q b q0 q1 k hk
    refine Or.inl ⟨k',hk',?_⟩
    have cm := (contract (p.v j) (q.v k)).trans close
    have t := D.triangle (a.v i) (p.v j) (q.v k)
    have s := D.triangle (a.v i) (q.v k) (b.v k')
    omega
  · obtain ⟨k',hk',last⟩ := track r c r0 r1 k hk
    refine Or.inr ⟨k',hk',?_⟩
    have cm := (contract (p.v j) (r.v k)).trans close
    have t := D.triangle (a.v i) (p.v j) (r.v k)
    have s := D.triangle (a.v i) (r.v k) (c.v k')
    omega

#print axioms four_point
end WellNestedWordProblem.CubicalGeometry.Coning
