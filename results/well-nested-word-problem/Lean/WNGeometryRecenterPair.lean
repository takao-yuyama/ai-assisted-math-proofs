import WNGeometryQuasiconvexLimitSet

/-! Moving the basepoint along a tracked limit ray keeps its pair with
a second, distinct endpoint uniformly separated in the visual topology. -/
namespace WellNestedWordProblem.Geometry.RayBoundary
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.Walls.Product
attribute [local instance] Electric.Combing.toGroup
variable {G T:Type} [GroupLaw G] {ev:T→G}
variable (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
local notation "X" => Boundary (wordDistance m) (1:G)
local notation "β" => boundaryAction m C hyp

theorem recentered_separation {a b:X} (k B:Nat) (ab:¬Close a b k)
    (n:Nat) (h:G) (near:(wordDistance m).d ((repr a).pt n) h≤B):
    ¬Close (β h⁻¹ a) (β h⁻¹ b) (B+k+4*C+1):=by
  let O:=wordDistance m
  let R:=repr a;let S:=repr b
  let L:=B+k+4*C+1
  let E:=3*O.d 1 h⁻¹+3*C
  intro same
  obtain ⟨N,tail⟩:=same
  let i:=N+n+L+L+E+E+1
  have iN:N≤ i:=by dsimp [i];omega
  have ni:n≤ i:=by dsimp [i];omega
  let p:=R.pt i;let q:=S.pt i
  let t:=h⁻¹*p;let v:=h⁻¹*q
  let x:=(repr (β h⁻¹ a)).pt i;let y:=(repr (β h⁻¹ b)).pt i
  have xr:O.d 1 x=i:=(repr (β h⁻¹ a)).rad i
  have yr:O.d 1 y=i:=(repr (β h⁻¹ b)).rad i
  have xt:O.d x t≤E:=moved_track m C hyp h⁻¹ a i
  have yv:O.d y v≤E:=moved_track m C hyp h⁻¹ b i
  have common:2*(L:Int)≤gp m x y:=by
    have d:=tail i i iN iN
    change 2*L+O.d x y≤O.d 1 x+O.d 1 y at d
    change _≤(O.d 1 x:Int)+O.d 1 y-O.d x y;omega
  have self (u v:G) (rad:O.d 1 u=i) (close:O.d u v≤E):2*(L:Int)≤gp m u v:=by
    have tr:=O.triangle 1 v u;rw [O.symm v u,rad] at tr
    change _≤(O.d 1 u:Int)+O.d 1 v-O.d u v
    rw [rad];dsimp only [i] at *;omega
  have d1:=self x t xr xt
  have d2:=self y v yr yv
  rw [sym m x t] at d1
  have fx:=four m C hyp t x y
  have fy:=four m C hyp t y v
  have final:2*(L:Int)-C-C≤gp m t v:=by omega
  have sep:=finite_depth m C hyp a b k ab i i
  change (O.d 1 p:Int)+O.d 1 q-O.d p q≤2*((k:Int)+2*C) at sep
  have pr:O.d 1 p=i:=R.rad i;have qr:O.d 1 q=i:=S.rad i
  rw [pr,qr] at sep
  have ats:O.d 1 t=O.d h p:=by simpa [t] using (translated m h⁻¹ h p)
  have bts:O.d 1 v=O.d h q:=by simpa [v] using (translated m h⁻¹ h q)
  have dist:O.d t v=O.d p q:=translated m h⁻¹ p q
  change 2*(L:Int)-C-C≤(O.d 1 t:Int)+O.d 1 v-O.d t v at final
  rw [ats,bts,dist] at final
  have off:O.d h (R.pt n)≤B:=by rw [O.symm];exact near
  have hp:=O.triangle h (R.pt n) p;rw [show O.d (R.pt n) p=i-n from R.iso n i ni] at hp
  have hq:=O.triangle h 1 q;rw [qr] at hq
  have ht:=O.triangle h (R.pt n) 1;rw [O.symm (R.pt n) 1,R.rad] at ht
  dsimp only [L] at final
  omega

theorem separated_translates (H:Subgroup G) {a b:X} (aa:a∈limitSet m H) (ab:a≠b):
    ∃L:Nat,∀n:Nat,∃h∈H,n≤(wordDistance m).d 1 h ∧ ¬Close (β h⁻¹ a) (β h⁻¹ b) L:=by
  obtain ⟨B,track⟩:=aa
  obtain ⟨k,rare⟩:=two_separate m C hyp a b ab
  have diff:¬Close a b k:=(rare a).resolve_left (fun no=>no (close_self a k))
  refine ⟨B+k+4*C+1,?_⟩
  intro n
  obtain ⟨h,hh,near⟩:=track (n+B)
  have tr:=(wordDistance m).triangle 1 h ((repr a).pt (n+B))
  rw [(repr a).rad,(wordDistance m).symm h _] at tr
  exact ⟨h,hh,by omega,recentered_separation m C hyp k B diff (n+B) h near⟩

#print axioms separated_translates
end WellNestedWordProblem.Geometry.RayBoundary
