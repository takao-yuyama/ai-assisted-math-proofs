import SurfaceMCFGGlue
import SurfaceMCFGInnerEuler

/-! Uniform edge-boundary comparisons derived from the two Euler inequalities.
All slopes are represented as pairs of integers. -/
namespace WellNestedWordProblem.SurfaceMCFG.Patches
open WellNestedWordProblem.SurfaceMCFG.Cayley
open WellNestedWordProblem.SurfaceMCFG.Cells (FaceUpper)
open WellNestedWordProblem.SurfaceMCFG.Binary (Point)

def valence (g : Nat) : Int := 4*(g:Int)
def excess (g : Nat) := valence g-2

theorem integer_sizes (P : Mesh V E) (l : List V) (nd : l.Nodup) :
    2*((P.star l).length:Int)=(P.degree:Int)*(l.length:Int)+((P.border l).length:Int) ∧
    2*((P.inside l).length:Int)=(P.degree:Int)*(l.length:Int)-((P.border l).length:Int) := by
  obtain ⟨a,b⟩ := P.edge_sizes l nd
  have a' := congrArg (fun n : Nat => (n:Int)) a
  have b' := congrArg (fun n : Nat => (n:Int)) b
  simp only [Int.natCast_mul,Int.natCast_add] at a' b'
  omega

theorem primal_degree (g : Nat) : ((primal g).degree:Int)=valence g := by
  change ((relator g).length:Int)=_; rw [degree]; simp [valence]
theorem dual_degree (g : Nat) : ((dual g).degree:Int)=valence g := primal_degree g

theorem lower_transfer (g : Nat) (u v : Int) : (primal g).Lower u v ↔ (dual g).Lower u v := by
  constructor
  · intro upper d nd
    have h := upper (trans d) (trans_nodup d nd)
    rw [border_trans] at h; simpa [trans] using h
  · intro upper k nd
    have h := upper (trans k) (trans_nodup k nd)
    rw [←border_trans,trans_twice] at h; simpa [trans] using h

theorem lower_face (g : Nat) (r : Point) : (dual g).Lower r.cost (r.len:Int) ↔ FaceUpper g r := by
  rw [←dual_upper]
  exact ⟨fun h k nd => by simpa [Int.mul_comm] using h k nd,fun h k nd => by simpa [Int.mul_comm] using h k nd⟩

theorem remove_error {a b c : Int} (ineq : ∀n : Nat,((n+1:Nat):Int)*a≤((n+1:Nat):Int)*b+c) : a≤b := by
  apply Classical.byContradiction
  intro bad
  let n := c.natAbs
  have orig := ineq n
  have h := Int.mul_le_mul_of_nonneg_left (show 1≤a-b by omega) (show 0≤((n+1:Nat):Int) by omega)
  have cmax := Int.le_natAbs (a := c)
  change c≤(n:Int) at cmax
  grind

theorem connected_edges (P : Mesh V E) (k : List V) (nd : k.Nodup) (con : P.Connected k) (o : V) (ho : o∈k) :
    k.length≤(P.inside k).length+1 := by
  let es := P.inside k
  have inside (e : E) : e∈es ↔ P.Internal k e := P.mem_inside k e
  have paths (x : V) (hx : x∈k) := (con o ho x hx).mono (fun e => (inside e).mpr)
  obtain ⟨vs,ts,tr,same,sub⟩ := Mesh.spanning ho (fun e => (inside e).mp) paths
  have t := tr.sizes
  have v := ((List.perm_ext_iff_of_nodup t.1 nd).mpr same).length_eq
  have e := t.2.1.length_le_of_subset sub
  change k.length≤es.length+1
  omega

theorem slope_upper {g : Nat} (pos : 0<g) {u v : Int} (nonneg : 0≤u) (bound : (dual g).Lower u v) :
    v≤excess g*u := by
  apply remove_error (c := 2*u)
  intro n
  let o := origin g
  have c : (dual g).Connected [o] := by rintro x hx y hy; obtain rfl := List.mem_singleton.mp hx; obtain rfl := List.mem_singleton.mp hy; exact .refl _
  obtain ⟨s,sn,so,con,sz,_⟩ := repeat_connected pos [o] (by simp) c o (by simp) n
  have size : (s.length:Int)=((n+1:Nat):Int) := by simp at sz; exact congrArg _ sz
  have fg := Int.ofNat_le.mpr (connected_edges (dual g) s sn con o so)
  have deg := (integer_sizes (dual g) s sn).2
  rw [dual_degree] at deg
  have per : ((dual g).border s).length≤excess g*(s.length:Int)+2 := by
    simp only [Int.natCast_add,Int.cast_ofNat_Int] at fg
    unfold excess; grind
  have weighted := Int.mul_le_mul_of_nonneg_left per nonneg
  have h := Int.le_trans (bound s sn) weighted
  rw [size] at h
  grind

private theorem inside_algebra (d u v I m p : Int) (eq : 2*I=d*m-p) (raw : (d*u+v)*(I-m)≤2*u*I) :
    ((d-2)*((d-2)*u+v)-4*u)*m≤((d-2)*u+v)*p := by
  have identity : ((d-2)*u+v)*p-((d-2)*((d-2)*u+v)-4*u)*m=2*(2*u*I-(d*u+v)*(I-m)) := by
    rw [show p=d*m-2*I by omega]; grind
  omega

theorem inner_transform {g : Nat} (pos : 2≤g) {u v : Int} (hu : 0≤u) (hv : 0≤v)
    (bound : (dual g).Lower u v) :
    (dual g).Lower (excess g*u+v) (excess g*(excess g*u+v)-4*u) := by
  let d := valence g
  let s := excess g
  have dg : 8≤d := by dsimp [d,valence]; omega
  have sg : 6≤s := by dsimp [s,excess,valence]; omega
  have h : 0≤s*u+v := Int.add_nonneg (Int.mul_nonneg (by omega) hu) hv
  have coeff : 0≤d*u+v := Int.add_nonneg (Int.mul_nonneg (by omega) hu) hv
  apply (lower_transfer g _ _).mp
  apply (primal g).connected_lower
  intro k nd con o ho
  obtain ⟨K,Kn,sub,Kcon,ex,bsub⟩ := Mesh.filled nd con ho (primal_connected o)
  let F := wholeFaces K
  let I : Int := ((primal g).inside K).length
  let m : Int := K.length
  let n : Int := F.length
  let p : Int := ((primal g).border K).length
  let q : Int := ((dual g).star F).length
  have all := ((dual g).star_nodup F).length_le_of_subset (whole_stars (by omega) K)
  have inside : q≤I := Int.ofNat_le.mpr all
  have eul := Int.ofNat_le.mpr (euler_inner (by omega : 0<g) K Kn Kcon ex o (sub ho))
  have e : I-m≤n := by dsimp [I,m,n,F]; omega
  have handshake := (integer_sizes (dual g) F (whole_nodup K)).1
  rw [dual_degree] at handshake
  have rhs := bound F (whole_nodup K)
  have weight := congrArg (fun x : Int => u*x) handshake
  have face : (d*u+v)*n≤2*u*q := by dsimp [d,n,q]; grind
  have x := Int.mul_le_mul_of_nonneg_left e coeff
  have y := Int.mul_le_mul_of_nonneg_left inside (show 0≤2*u by omega)
  have eq := (integer_sizes (primal g) K Kn).2
  rw [primal_degree] at eq
  change 2*I=d*m-p at eq
  have filled : (s*(s*u+v)-4*u)*m≤(s*u+v)*p := by
    exact inside_algebra d u v I m p eq (Int.le_trans x (Int.le_trans face y))
  have small : (k.length:Int)≤m := Int.ofNat_le.mpr (nd.length_le_of_subset sub)
  have per : p≤((primal g).border k).length := Int.ofNat_le.mpr (((primal g).border_nodup K).length_le_of_subset bsub)
  change (s*(s*u+v)-4*u)*(k.length:Int)≤(s*u+v)*_
  by_cases plus : 0≤s*(s*u+v)-4*u
  · exact Int.le_trans (Int.mul_le_mul_of_nonneg_left small plus) (Int.le_trans filled (Int.mul_le_mul_of_nonneg_left per h))
  · exact Int.le_trans (Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)) (Int.mul_nonneg h (by omega))

end WellNestedWordProblem.SurfaceMCFG.Patches
