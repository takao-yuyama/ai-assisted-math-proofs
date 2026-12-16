import WNBoundaryHeightNeighborhood
import WNGeometryBoundaryAction
namespace WellNestedWordProblem.Geometry.RayBoundary
open WellNestedWordProblem.Geometry.TriangleCore Filter
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
attribute [local instance] Electric.Combing.toGroup
variable {G T:Type} [GroupLaw G] {ev:T→G}

/-- Visual rays based at the varying centers and passing near x have
a simultaneous limit. Its integer height increases by exactly one
per edge, beginning within 4C of x. -/
theorem ascending_ray (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C) (unb:Unbounded m)
    (c:Nat→G) (b:G→Int) (limit:HeightLimit (wordDistance m) 1 c b) (x:G)
    (eq:∀n,(wordDistance m).d (c n) x=(wordDistance m).d (c n) 1) :
    ∃(v:Nat→G),(wordDistance m).d x (v 0)≤4*C ∧ (∀i j,i≤j → (wordDistance m).d (v i) (v j)=j-i) ∧
      ∀i,b (v i)=(i:Int) := by
  classical
  let O := wordDistance m
  let R (n:Nat) := O.d (c n) x
  choose p near using (fun n=>visual m C hyp unb ((c n)⁻¹*x))
  let w (n i:Nat) := c n*(repr (p n)).pt (R n+i)
  have move_ (g u v:G) : O.d (g*u) (g*v)=O.d u v := MullerSchupp.CenterGeometry.dist_translate m.norm _ _ _
  have base (n:Nat) : O.d 1 ((c n)⁻¹*x)=R n := by
    have h := move_ (c n)⁻¹ (c n) x; rwa [inv_mul_cancel] at h
  have start (n:Nat) : O.d x (w n 0)≤4*C := by
    have near_ := near n
    change O.d ((c n)⁻¹*x) ((repr (p n)).pt (O.d 1 ((c n)⁻¹*x)))≤4*C at near_
    rw [base n] at near_
    have h := move_ (c n) ((c n)⁻¹*x) ((repr (p n)).pt (R n))
    rw [mul_inv_cancel_left] at h
    simpa [w] using h.le.trans near_
  have iso (n i j:Nat) (ij:i≤j) : O.d (w n i) (w n j)=j-i := by
    dsimp only [w]; rw [move_,(repr (p n)).iso _ _ (by omega)]; omega
  have rad (n i:Nat) : O.d (c n) (w n i)=R n+i := by
    have h := move_ (c n) 1 ((repr (p n)).pt (R n+i))
    rw [mul_one,(repr (p n)).rad] at h; exact h
  have coord (i:Nat) : ∃g:G,∀ᶠ n in SampleFilter,w n i=g := by
    apply choose_bounded_coordinate m _ (O.d 1 x+4*C+i)
    apply Filter.Eventually.of_forall; intro n
    have l := O.triangle 1 x (w n 0); have r := O.triangle 1 (w n 0) (w n i)
    have s := start n; have t := iso n 0 i (Nat.zero_le _)
    change O.d 1 (w n i)≤O.d 1 x+4*C+i; omega
  choose v stable using coord
  refine ⟨v,?_,?_,?_⟩
  · obtain ⟨n,h⟩ := (stable 0).exists; rw [←h]; exact start n
  · intro i j ij
    obtain ⟨n,hi,hj⟩ := ((stable i).and (stable j)).exists
    rw [←hi,←hj]; exact iso n i j ij
  · intro i
    obtain ⟨n,h,e⟩ := ((stable i).and (limit (v i))).exists
    rw [←h,rad,h] at e
    have r : R n=O.d (c n) 1 := eq n
    change (↑(R n+i):Int)-O.d (c n) 1=b (v i) at e
    omega

/-- A unit-speed ray with linearly ascending height is followed by
the representative of an ordinary boundary point, uniformly in time. -/
theorem tracks_from_origin (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
    (v:Nat→G) (iso:∀i j,i≤j → (wordDistance m).d (v i) (v j)=j-i) :
    ∃(p:Boundary (wordDistance m) (1:G)) (K:Nat),∀i,(wordDistance m).d (v i) ((repr p).pt i)≤K := by
  let O := wordDistance m
  let g := v 0
  let r:Ray O (1:G) := {
    pt := fun i=>g⁻¹*v i
    start := inv_mul_cancel _
    iso := fun i j ij=>(MullerSchupp.CenterGeometry.dist_translate m.norm g⁻¹ (v i) (v j)).trans (iso i j ij) }
  let p := point r
  have same : Same (repr p) r := Quotient.exact (s:=equivalence O 1) (point_repr p)
  refine ⟨move m C hyp g p,3*O.d 1 g+5*C,?_⟩
  intro i
  have h := moved_track m C hyp g p i
  have near := uniform_same C hyp (repr p) r same i
  have e := MullerSchupp.CenterGeometry.dist_translate m.norm g ((repr p).pt i) (r.pt i)
  change O.d (g*(repr p).pt i) (g*(g⁻¹*v i))=O.d ((repr p).pt i) (r.pt i) at e
  rw [mul_inv_cancel_left] at e
  have tri := O.triangle ((repr (move m C hyp g p)).pt i) (g*(repr p).pt i) (v i)
  rw [O.symm (v i)]
  change O.d _ _≤3*O.d 1 g+3*C at h
  change O.d _ _≤2*C at near
  omega

end WellNestedWordProblem.Geometry.RayBoundary
#print axioms WellNestedWordProblem.Geometry.RayBoundary.ascending_ray
#print axioms WellNestedWordProblem.Geometry.RayBoundary.tracks_from_origin
