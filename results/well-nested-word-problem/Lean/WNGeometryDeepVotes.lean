import WNGeometryTripleVotes
import WNGeometrySchreierColors

/-! Both majority halfspaces contain infinitely many right cosets. On a
ray to either open side two of the three translated test points
eventually lie in that side. The same ray leaves every finite set of
right cosets. -/
namespace WellNestedWordProblem.Geometry.RayBoundary
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.Walls.Product Set
attribute [local instance] Electric.Combing.toGroup
variable {G T:Type} [GroupLaw G] {ev:T→G}

theorem ray_votes (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
    (unb:Unbounded m) (t:Triple (Boundary (wordDistance m) (1:G))) (p:Boundary (wordDistance m) (1:G))
    (U:Set _) (op:IsOpen U) (up:p∈U) :
    ∃N:Nat,∀n,N≤n → t.two (fun w=>(boundaryAction m C hyp ((repr p).pt n)) w∈U) := by
  let O:=wordDistance m
  obtain ⟨a,around⟩ := op p up; obtain ⟨k,two⟩ := triple_separates m C hyp t
  choose σ near using visual m C hyp unb
  refine ⟨a+(2*(k+2*C)+2*(4*C))+0+2*C,?_⟩; intro n large
  let g:=(repr p).pt n
  have len:O.d 1 g=n := (repr p).rad n
  have backward:O.d 1 g⁻¹=n := by
    have eq : O.d 1 g⁻¹=O.d g 1 := by simpa using (translated m g 1 g⁻¹).symm
    rw [eq,O.symm]; exact len
  have origin:O.d ((repr p).pt (O.d 1 g)) g≤0 := by rw [len]; exact (O.refl _).le
  have other : O.d g⁻¹ ((repr (σ g⁻¹)).pt (O.d 1 g))≤4*C := by rw [len,←backward]; exact near g⁻¹
  apply t.mono _ (two (σ g⁻¹)); intro w miss
  exact around _ (direction_after_translation m C hyp p (σ g⁻¹) w g a k 0 (4*C) origin other (len ▸ large) miss)

theorem votes_both_infinite (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
    {h:G} (inj:Function.Injective (fun z:Int=>h^z)) {p q:Boundary (wordDistance m) (1:G)}
    (pos:Shadows m (repr p) (fun n=>h^n)) (neg:Shadows m (repr q) (fun n=>h⁻¹^n))
    (S:BoundarySides p q) (stable:∀j:Int,∀w,(boundaryAction m C hyp (h^j)) w∈S.left ↔ w∈S.left)
    (t:Triple (Boundary (wordDistance m) (1:G))) (F:Finset (Schreier.Vertex h)) (b:Bool) :
    ∃g:G,Schreier.vertex h g∉F ∧ vote m C hyp t S.left g=b := by
  classical
  let O:=wordDistance m
  have unb : Unbounded m := by intro R; obtain ⟨n,bound⟩:=powers_diverge m inj R; exact ⟨h^n,bound _ le_rfl⟩
  obtain ⟨_,_,_,_,tails⟩ := Schreier.schreier_colors m C hyp inj pos neg S stable
  let L:=F.sup (fun v=>O.d 1 (Schreier.normal m h v))
  have missing (s) (safe:s∈({p,q}:Set _)ᶜ) : ∃N:Nat,∀n,N≤n → Schreier.vertex h ((repr s).pt n)∉F := by
    obtain ⟨N,past⟩ := tails s safe (L+1)
    refine ⟨N,?_⟩; intro n hn inside
    let v:=Schreier.vertex h ((repr s).pt n)
    have bound:O.d 1 (Schreier.normal m h v)≤L := Finset.le_sup (f:=fun v=>O.d 1 (Schreier.normal m h v)) inside
    have depth:L+1≤O.d 1 (Schreier.normal m h v) := (past n hn).1
    omega
  cases b with
  | true =>
    obtain ⟨s,inL⟩ := S.leftNonempty
    obtain ⟨A,far⟩ := missing s (by rw [←S.cover]; exact Or.inl inL)
    obtain ⟨B,mark⟩ := ray_votes m C hyp unb t s S.left S.openLeft inL
    exact ⟨_,far (max A B) (Nat.le_max_left ..),decide_eq_true (mark _ (Nat.le_max_right ..))⟩
  | false =>
    obtain ⟨s,inR⟩ := S.rightNonempty
    obtain ⟨A,far⟩ := missing s (by rw [←S.cover]; exact Or.inr inR)
    obtain ⟨B,mark⟩ := ray_votes m C hyp unb t s S.right S.openRight inR
    let n:=max A B; let g:=(repr s).pt n
    refine ⟨g,far n (Nat.le_max_left ..),decide_eq_false ?_⟩
    apply (t.not_two _).mpr
    exact t.mono (fun w (h:(boundaryAction m C hyp g) w∈S.right)=>fun left=>Set.disjoint_left.mp S.disjoint left h) (mark n (Nat.le_max_right ..))

#print axioms votes_both_infinite
end WellNestedWordProblem.Geometry.RayBoundary
