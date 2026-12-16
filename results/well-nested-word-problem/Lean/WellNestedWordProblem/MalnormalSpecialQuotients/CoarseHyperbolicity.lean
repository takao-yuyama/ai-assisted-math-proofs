import WNGeometryCoarseRayTracking
import WNGeometryPolygonTracking

/-! A geodesic metric with a controlled coarse embedding into a
geodesic hyperbolic metric is four-point hyperbolic. The
correspondence of the three sides is used in both directions. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.Tracking
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.RayBoundary
variable {V W:Type} {D:Distance V} {O:Distance W} {f:V→W}

theorem hyperbolic_pullback (geo:Geodesic D) (target:Geodesic O) (ctrl:MetricControl D O f)
    (C:Nat) (hyp:Rips.FourPoint O C):∃J:Nat,Rips.FourPoint D J:=by
  obtain ⟨R,corr⟩:=coarse_arc_correspondence ctrl C hyp
  let scale:=ctrl.lower*(2*R+2*C+1)
  refine ⟨6*scale+2,four_point_of_slim geo scale ?_⟩
  intro a b c root dst far i hi
  obtain ⟨A,A0,A1,_⟩:=target (f a.first) (f a.last)
  obtain ⟨B,B0,B1,_⟩:=target (f b.first) (f b.last)
  obtain ⟨E,E0,E1,_⟩:=target (f c.first) (f c.last)
  obtain ⟨j,hj,at_j⟩:=(corr a A A0.symm A1.symm).1 i hi
  have bring {v:V} {k:W} (hk:O.d (A.v j) k≤2*C) (near:O.d (f v) k≤R):D.d (a.v i) v≤scale:=by
    apply (ctrl.undistorted _ _).trans
    apply Nat.mul_le_mul_left
    have h:=O.triangle (f (a.v i)) (A.v j) k
    have h':=O.triangle (f (a.v i)) k (f v)
    rw [O.symm k (f v)] at h'
    omega
  rcases triangle_near C hyp A B E (A0.trans ((congrArg f root).trans B0.symm))
      (A1.trans ((congrArg f dst).trans E0.symm)) (B1.trans ((congrArg f far).trans E1.symm)) j hj with ⟨k,hk,close⟩|⟨k,hk,close⟩
  · obtain ⟨l,hl,dist⟩:=(corr b B B0.symm B1.symm).2 k hk
    exact .inl ⟨l,hl,bring close dist⟩
  · obtain ⟨l,hl,dist⟩:=(corr c E E0.symm E1.symm).2 k hk
    exact .inr ⟨l,hl,bring close dist⟩

#print axioms hyperbolic_pullback
end WellNestedWordProblem.MalnormalSpecialQuotients.Tracking

