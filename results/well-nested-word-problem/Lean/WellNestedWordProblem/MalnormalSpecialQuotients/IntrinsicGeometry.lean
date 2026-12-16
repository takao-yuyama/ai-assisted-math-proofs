import WellNestedWordProblem.MalnormalSpecialQuotients.CoarseHyperbolicity
import WellNestedWordProblem.MalnormalSpecialQuotients.OrbitalSuperconvexity
import WNGeometryQuasiconvexGenerators
import WNGeometryOrdinaryHyperbolicity

/-! A quasiconvex embedding gives the intrinsic hyperbolic geometry
used by the double-dot construction. The metric on the source is
the actual word metric of its chosen symmetric marking. -/

namespace WellNestedWordProblem.Geometry.Quasiconvex

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.RayBoundary
attribute [local instance] Electric.Combing.toGroup

variable {A H T U : Type} [GroupLaw A] [GroupLaw H] {ev : T → A} {gen : U → H}

private theorem distance_from_one {G V : Type} [GroupLaw G] {e : V → G}
    (k : Marking e) (x y : G) :
    (wordDistance k).d 1 (x⁻¹*y) = (wordDistance k).d x y := by
  have eq := MullerSchupp.CenterGeometry.dist_translate k.norm x 1 (x⁻¹*y)
  change (wordDistance k).d (x*1) (x*(x⁻¹*y)) = (wordDistance k).d 1 (x⁻¹*y) at eq
  simpa only [mul_one,mul_inv_cancel_left] using eq.symm

/-- Traversing an ambient geodesic and projecting its vertices to the
quasiconvex subgroup bounds intrinsic distances by ambient ones. -/
theorem metric_control_of_quasiconvex_range (m : Marking ev) (n : Marking gen)
    (f : H →* A) (inj : Function.Injective f) (Q : ℕ)
    (qc : IsQuasiconvex m f.range Q) :
    Nonempty (MetricControl (wordDistance n) (wordDistance m) f) := by
  classical
  let D := wordDistance n
  let O := wordDistance m
  let upper := n.letters.toFinset.sup (fun t => m.norm.len (f (gen t)))
  have lip := WellNestedWordProblem.MalnormalSpecialQuotients.Hull.unit_lipschitz (O := O) (OrdinaryHyperbolicity.geodesic n) f upper (by
    intro x y one
    obtain ⟨t,edge⟩ := OrdinaryHyperbolicity.edge n x y one
    change m.norm.len ((f x)⁻¹*f y) ≤ upper
    rw [←edge,map_mul,inv_mul_cancel_left]
    exact Finset.le_sup (f := fun t => m.norm.len (f (gen t))) (List.mem_toFinset.mpr (n.all t)))
  let ball := (MullerSchupp.Treewidth.finiteBall m 1 (2*Q+1)).toFinset
  have bounded : {z : H | O.d 1 (f z) ≤ 2*Q+1}.Finite := by
    apply (ball.finite_toSet.preimage inj.injOn).subset
    intro z hz
    exact List.mem_toFinset.mpr (MullerSchupp.Treewidth.contains_ball m 1 (f z) (2*Q+1) hz)
  let L := bounded.toFinset.sup (D.d 1)
  have step (x y : H) (near : O.d (f x) (f y) ≤ 2*Q+1) : D.d x y ≤ L := by
    rw [←distance_from_one n x y]
    apply Finset.le_sup (f := D.d 1)
    apply bounded.mem_toFinset.mpr
    change O.d 1 (f (x⁻¹*y)) ≤ 2*Q+1
    rw [map_mul,map_inv,distance_from_one m]
    exact near
  refine ⟨⟨upper,2*L,lip,?_⟩⟩
  intro x y
  obtain ⟨a,first,last,length⟩ := OrdinaryHyperbolicity.geodesic m (f x) (f y)
  change a.n = O.d (f x) (f y) at length
  have close (i : ℕ) (hi : i ≤ a.n) : ∃ z : H, O.d (a.v i) (f z) ≤ Q := by
    obtain ⟨p,⟨z,rfl⟩,near⟩ := qc a (first ▸ ⟨x,rfl⟩) (last ▸ ⟨y,rfl⟩) i hi
    exact ⟨z,near⟩
  let z (i : ℕ) := if hi : i ≤ a.n then (close i hi).choose else x
  have near (i : ℕ) (hi : i ≤ a.n) : O.d (a.v i) (f (z i)) ≤ Q := by
    simpa only [z,dite_eq_left hi] using (close i hi).choose_spec
  have walked (i : ℕ) (hi : i ≤ a.n) : D.d (z 0) (z i) ≤ L*i := by
    induction i with
    | zero => simp only [D.refl,Nat.mul_zero,le_refl]
    | succ i ih =>
      have half : O.d (f (z i)) (a.v (i+1)) ≤ Q+1 := by
        apply (O.triangle _ (a.v i) _).trans
        rw [O.symm (f (z i)) (a.v i),a.iso i (i+1) (by omega) hi]
        have left := near i (by omega)
        omega
      have adjacent := step (z i) (z (i+1)) (by
        have h := O.triangle (f (z i)) (a.v (i+1)) (f (z (i+1)))
        have endNear := near (i+1) hi
        omega)
      rw [Nat.mul_succ]
      exact (D.triangle _ (z i) _).trans (Nat.add_le_add (ih (by omega)) adjacent)
  have entry := step x (z 0) (by
    have h := near 0 (Nat.zero_le a.n)
    change O.d a.first (f (z 0)) ≤ Q at h
    rw [first] at h
    omega)
  have exit := step (z a.n) y (by
    have h := near a.n le_rfl
    change O.d a.last (f (z a.n)) ≤ Q at h
    rw [last,O.symm] at h
    omega)
  calc
    D.d x y ≤ D.d x (z 0) + (D.d (z 0) (z a.n) + D.d (z a.n) y) :=
      (D.triangle _ (z 0) _).trans (Nat.add_le_add_left (D.triangle _ (z a.n) _) _)
    _ ≤ L*(a.n+2) := by
      rw [Nat.mul_add,Nat.mul_two]
      have h := walked a.n le_rfl
      omega
    _ ≤ (2*L)*(O.d (f x) (f y)+1) := by
      rw [length,Nat.mul_comm 2 L,Nat.mul_assoc]
      exact Nat.mul_le_mul_left L (by omega)

/-- Quasiconvex subgroups in the ambient group induce quasiconvex
subgroups in the intrinsically marked source of the embedding. -/
theorem intrinsic_geometry_of_quasiconvex_range (m : Marking ev) (n : Marking gen)
    (f : H →* A) (inj : Function.Injective f) (C Q : ℕ)
    (hyp : Rips.FourPoint (wordDistance m) C) (qc : IsQuasiconvex m f.range Q) :
    ∃ J : ℕ, Rips.FourPoint (wordDistance n) J ∧
      ∀ (P : Set H) (S : ℕ), SetConvex (wordDistance m) (f '' P) S →
        ∃ R : ℕ, SetConvex (wordDistance n) P R := by
  obtain ⟨ctrl⟩ := metric_control_of_quasiconvex_range m n f inj Q qc
  obtain ⟨J,hyper⟩ := WellNestedWordProblem.MalnormalSpecialQuotients.Tracking.hyperbolic_pullback
    (OrdinaryHyperbolicity.geodesic n) (OrdinaryHyperbolicity.geodesic m) ctrl C hyp
  obtain ⟨M,corr⟩ := coarse_arc_correspondence ctrl C hyp
  refine ⟨J,hyper,fun P S q => ⟨ctrl.lower*(M+S+1),?_⟩⟩
  intro a left right i hi
  obtain ⟨b,b0,b1,_⟩ := OrdinaryHyperbolicity.geodesic m (f a.first) (f a.last)
  obtain ⟨j,hj,close⟩ := (corr a b b0.symm b1.symm).1 i hi
  obtain ⟨_,⟨p,pP,rfl⟩,dp⟩ := q b (b0 ▸ ⟨a.first,left,rfl⟩) (b1 ▸ ⟨a.last,right,rfl⟩) j hj
  refine ⟨p,pP,(ctrl.undistorted _ _).trans (Nat.mul_le_mul_left _ ?_)⟩
  exact Nat.add_le_add_right (((wordDistance m).triangle _ (b.v j) _).trans (Nat.add_le_add close dp)) 1

end WellNestedWordProblem.Geometry.Quasiconvex

#print axioms WellNestedWordProblem.Geometry.Quasiconvex.intrinsic_geometry_of_quasiconvex_range
