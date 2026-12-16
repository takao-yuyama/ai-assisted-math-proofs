import WNGeometryDeepVotes
import WNGeometryBoundaryEnds

/-! An honest two-sided partition of a one-ended Cayley graph has
infinitely many changing edges of some generator. Majority partitions
arising from two nonempty open boundary sides have both sides infinite. -/
namespace WellNestedWordProblem.Geometry.RayBoundary
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex Set
attribute [local instance] Electric.Combing.toGroup
variable {G T:Type} [GroupLaw G] {ev:T→G}

theorem generator_discrepancies (m:Marking ev) (endG:OneEnded ev) (V:Set G)
    (left:V.Infinite) (right:Vᶜ.Infinite):
    ∃s:T,{x:G | ¬(x∈V ↔ x*ev s∈V)}.Infinite:=by
  classical
  by_contra fail
  have fin (s:T):{x:G | ¬(x∈V ↔ x*ev s∈V)}.Finite:=by
    by_contra inf
    exact fail ⟨s,inf⟩
  let F:=⋃s∈(m.letters.toFinset : Set T),{x:G | ¬(x∈V ↔ x*ev s∈V)}
  have finite:F.Finite:=m.letters.toFinset.finite_toSet.biUnion (fun s _=>fin s)
  obtain ⟨B,bf,paths⟩:=endG F finite
  obtain ⟨x,xv,xb⟩:=left.exists_notMem_finite bf
  obtain ⟨y,yv,yb⟩:=right.exists_notMem_finite bf
  have const {a b:G} (w:WalkIn (MullerSchupp.Layers.Edge ev) (fun z=>z∉F) a b):
      a∈V ↔ b∈V:=by
    induction w with
    | nil h => rfl
    | snoc walk e _ ih =>
      obtain ⟨s,rfl⟩:=e
      apply ih.trans
      by_contra bad
      exact walk.last (mem_iUnion₂.mpr ⟨s,(List.mem_toFinset.mpr (m.all s)),bad⟩)
  exact yv ((const (paths x xb y yb)).mp xv)

variable (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
local notation "Y" => Boundary (wordDistance m) (1:G)
local notation "β" => boundaryAction m C hyp

def majoritySet (t:Triple Y) (U:Set Y):Set G:={g | t.two (fun w=>β g w∈U)}

theorem open_majority_infinite (unb:Unbounded m) (t:Triple Y) (p:Y) (U:Set Y)
    (uo:IsOpen U) (pu:p∈U): (majoritySet m C hyp t U).Infinite:=by
  obtain ⟨N,yes⟩:=ray_votes m C hyp unb t p U uo pu
  intro fin
  let M:=fin.toFinset.sup (fun x=>(wordDistance m).d 1 x)
  let k:=M+N+1
  have inside:(repr p).pt k∈majoritySet m C hyp t U:=yes k (by dsimp [k];omega)
  have le:(wordDistance m).d 1 ((repr p).pt k)≤M:=Finset.le_sup (f:=fun x=>(wordDistance m).d 1 x) (fin.mem_toFinset.mpr inside)
  rw [(repr p).rad] at le
  dsimp [k] at le;omega

theorem majority_complement (t:Triple Y) (U:Set Y):
    majoritySet m C hyp t Uᶜ=(majoritySet m C hyp t U)ᶜ:=by
  ext g;exact (t.not_two (fun w=>β g w∈U)).symm

theorem majority_translate (t:Triple Y) (U:Set Y) (d:G) :
    majoritySet m C hyp t (β d '' U)=(fun g:G=>d*g) '' majoritySet m C hyp t U:=by
  ext g
  constructor
  · intro h
    refine ⟨d⁻¹*g,?_,by simp⟩
    change t.two (fun w=>β (d⁻¹*g) w∈U)
    change t.two (fun w=>β g w∈β d '' U) at h
    apply t.mono _ h; intro w hit
    obtain ⟨v,vu,vw⟩:=hit
    change β (d⁻¹*g) w∈U
    rw [map_mul,Homeomorph.mul_apply,map_inv,Homeomorph.inv_apply,←vw,Homeomorph.symm_apply_apply]
    exact vu
  · rintro ⟨k,marked,rfl⟩
    change t.two (fun w=>β (d*k) w∈β d '' U)
    change t.two (fun w=>β k w∈U) at marked
    apply t.mono _ marked; intro w wk
    exact ⟨_,wk,by rw [map_mul,Homeomorph.mul_apply]⟩

#print axioms generator_discrepancies
end WellNestedWordProblem.Geometry.RayBoundary
