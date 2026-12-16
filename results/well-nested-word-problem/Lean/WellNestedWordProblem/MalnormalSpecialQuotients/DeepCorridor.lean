import WellNestedWordProblem.MalnormalSpecialQuotients.AlternatingCorridor

/-! A long alternating itinerary staying in a peripheral orbit
cannot have an interior long span in a different peripheral
carrier. Endpoint distances may vary between itineraries; the
overlap radius in the middle depends only on hyperbolicity. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.BrokenGeodesic WellNestedWordProblem.MalnormalSpecialQuotients.Superconvex
variable {V:Type} {D:Distance V}

theorem count_distance (C:Nat) (hyp:Rips.FourPoint D C) (v:Nat→V) (n:Nat)
    (corners:Corners D v (fun _=>C) n) (long:∀i,i<n→3*C<D.d (v i) (v (i+1))):
    ∀i j,i≤j→j≤n→j-i≤D.d (v i) (v j):=by
  intro i j le cap
  let p (s:Nat):=v (i+s)
  let k:=n-i
  have turns:Corners D p (fun _=>C) k:=fun a h=>corners (i+a) (by dsimp [k] at h;omega)
  have gaps:Gaps D C p (fun _=>C) k:=by
    intro a h
    have d:=long (i+a) (by dsimp [k] at h;omega)
    change C+C+3*C<2*D.d (v (i+a)) (v (i+a+1));omega
  have radiusBound (a:Nat) (valid:a≤k):a≤D.d (p 0) (p a):=by
    induction a with
    | zero=>exact Nat.zero_le _
    | succ a ih=>
      have prev:=ih (by omega)
      have step:=prefix_bound C hyp p (fun _=>C) k turns gaps a (by omega)
      have d:=long (i+a) (by dsimp [k] at valid;omega)
      change 3*C<D.d (p a) (p (a+1)) at d
      omega
  simpa only [p,Nat.add_zero,Nat.add_sub_of_le le] using radiusBound (j-i) (by dsimp [k];omega)

theorem deep_vertex_by_metric_depth (geo:Geodesic D) (C Q:Nat) (hyp:Rips.FourPoint D C) (Y:Set V) (qc:SetConvex D Y Q)
    (v:Nat→V) (n:Nat) (turn:Corners D v (fun _=>C) n) (long:∀i,i<n→3*C<D.d (v i) (v (i+1)))
    (R j:Nat) (left:v 0∈Superconvex.neighborhood D Y R) (right:v n∈Superconvex.neighborhood D Y R)
    (interior : 0<j ∧ j<n)
    (lo : R+8*C<D.d (v 0) (v j)) (hi : R+8*C<D.d (v j) (v n)):v j∈Superconvex.neighborhood D Y (Q+8*C):=by
  have cap:j≤n:=by omega
  obtain ⟨a,a0,a1,an⟩:=geo (v 0) (v n)
  let i:=min (D.d a.first (v j)) a.n
  have inside:i≤a.n:=Nat.min_le_right .. 
  have gaps:Gaps D C v (fun _=>C) n:=fun i hi=>by have :=long i hi;change C+C+3*C<2*D.d (v i) (v (i+1));omega
  have eql:j-1+1=j:=by omega
  have loss:=interior_excess C hyp v (fun _=>C) n turn gaps (j-1) (by omega)
  rw [eql,←a0,←a1,a.endpoints] at loss
  have four:=hyp (a.v i) (v j) a.first a.last
  rw [a.endpoints,D.symm (a.v i) a.first,a.from_first _ inside,a.to_last _ inside] at four
  have close:D.d (a.v i) (v j)≤4*C:=by dsimp [i] at *;omega
  have tri:=D.triangle a.first (a.v i) (v j)
  have tri':=D.triangle (v j) (a.v i) a.last
  rw [a.from_first _ inside,a0] at tri
  rw [D.symm (v j) (a.v i),a.to_last _ inside,a1] at tri'
  obtain ⟨z,hz,near⟩:=middle geo C Q hyp Y qc a R i (a0.symm ▸ left) (a1.symm ▸ right) (by omega) (by omega)
  have final_:=D.triangle (v j) (a.v i) z
  rw [D.symm (v j) (a.v i)] at final_
  exact ⟨z,hz,by omega⟩

theorem deep_vertex (geo:Geodesic D) (C Q:Nat) (hyp:Rips.FourPoint D C) (Y:Set V) (qc:SetConvex D Y Q)
    (v:Nat→V) (n:Nat) (turn:Corners D v (fun _=>C) n) (long:∀i,i<n→3*C<D.d (v i) (v (i+1)))
    (R j:Nat) (left:v 0∈Superconvex.neighborhood D Y R) (right:v n∈Superconvex.neighborhood D Y R)
    (lo:R+8*C<j) (hi:j+R+8*C<n):v j∈Superconvex.neighborhood D Y (Q+8*C) := by
  have lj := count_distance C hyp v n turn long 0 j (Nat.zero_le _) (by omega)
  have jn := count_distance C hyp v n turn long j n (by omega) le_rfl
  simp only [Nat.sub_zero] at lj
  exact deep_vertex_by_metric_depth geo C Q hyp Y qc v n turn long R j left right
    (by omega) (lo.trans_le lj) (by omega)

#print axioms deep_vertex_by_metric_depth
#print axioms deep_vertex
end WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts
