import WNGeometryBoundaryCompact
import WNGeometryConeExtension

/-! In an unbounded hyperbolic Cayley graph every vertex is uniformly
near a based geodesic ray at the same depth. There are always two
distinct boundary points. -/
namespace WellNestedWordProblem.Geometry.RayBoundary
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.Walls WellNestedWordProblem.Geometry.Walls.Product
attribute [local instance] Electric.Combing.toGroup
variable {G T:Type} [GroupLaw G] {ev:T→G}

def Unbounded (m:Marking ev) := ∀n:Nat,∃g:G,n≤(wordDistance m).d 1 g

private theorem top_qc (m:Marking ev) : IsQuasiconvex m (⊤:Subgroup G) 0 :=
  fun a _ _ i _=>⟨a.v i,trivial,((wordDistance m).refl _).le⟩

theorem visual (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
    (unb:Unbounded m) (x:G) : ∃p:Boundary (wordDistance m) (1:G),
    (wordDistance m).d x ((repr p).pt ((wordDistance m).d 1 x))≤4*C := by
  let O := wordDistance m
  let t := O.d 1 x
  have unbounded (n:Nat) : ∃v∈(⊤:Subgroup G),n≤O.d 1 v := by obtain ⟨v,h⟩ := unb n; exact ⟨v,trivial,h⟩
  choose y _ far ahead using (fun n=>extend m C hyp (⊤:Subgroup G) 0 (top_qc m) unbounded x trivial n)
  choose a starts ends extent using (fun n=>OrdinaryHyperbolicity.geodesic m (1:G) (y n))
  obtain ⟨f,f0,iso,toward⟩ := radial_limit m a starts (fun n=>extent n ▸ far n)
  let r : Ray O (1:G) := ⟨f,f0,iso⟩
  obtain ⟨n,_,long,hit⟩ := toward t 0
  have back := (a n).to_last t long
  rw [hit,ends n,extent n] at back
  have near := four m C hyp x (y n) (f t)
  have h := ahead n
  have size : O.d 1 (f t)=t := r.rad t
  have whole : t≤O.d 1 (y n) := (extent n) ▸ long
  change O.d (f t) (y n)=O.d 1 (y n)-t at back
  change min ((t:Int)+O.d 1 (y n)-O.d x (y n)) ((O.d 1 (y n):Int)+O.d 1 (f t)-O.d (y n) (f t))≤
    (t:Int)+O.d 1 (f t)-O.d x (f t)+C at near
  rw [O.symm (y n) (f t),size] at near
  change 2*(t:Int)-(2*0+C)≤t+O.d 1 (y n)-O.d x (y n) at h
  have atRay : O.d x (r.pt t)≤2*C := by change O.d x (f t)≤2*C; omega
  let p := point r
  have same : Same (repr p) r := Quotient.exact (s:=equivalence O 1) (point_repr p)
  have represent := uniform_same C hyp (repr p) r same t
  rw [O.symm] at represent
  refine ⟨p,?_⟩
  change O.d x ((repr p).pt t)≤4*C
  exact (O.triangle ..).trans ((Nat.add_le_add atRay represent).trans (by omega))

theorem nontrivial_boundary (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
    (unb:Unbounded m) : Nontrivial (Boundary (wordDistance m) (1:G)) := by
  let O := wordDistance m
  have unbounded (n:Nat) : ∃v∈(⊤:Subgroup G),n≤O.d 1 v := by obtain ⟨v,h⟩ := unb n; exact ⟨v,trivial,h⟩
  obtain ⟨x,_,y,_,xl,yl,opp⟩ := pair m (⊤:Subgroup G) 0 (top_qc m) unbounded (8*C+1)
  obtain ⟨p,hx⟩ := visual m C hyp unb x
  obtain ⟨q,hy⟩ := visual m C hyp unb y
  refine ⟨p,q,?_⟩; rintro rfl
  let l := O.d 1 x
  let k := O.d 1 y
  let r := repr p
  have ldist := O.triangle x (r.pt l) (r.pt k)
  have rdist := O.triangle x (r.pt k) y
  rw [O.symm (r.pt k) y] at rdist
  change O.d x (r.pt l)≤4*C at hx
  change O.d y (r.pt k)≤4*C at hy
  change 8*C+1≤l at xl
  change 8*C+1≤k at yl
  change (l:Int)+k-O.d x y≤2*0 at opp
  rcases Nat.le_total l k with le|le
  · rw [r.iso l k le] at ldist; omega
  · rw [O.symm (r.pt l) (r.pt k),r.iso k l le] at ldist; omega

#print axioms visual
#print axioms nontrivial_boundary
end WellNestedWordProblem.Geometry.RayBoundary
