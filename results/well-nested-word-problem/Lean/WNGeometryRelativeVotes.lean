import WNGeometryVoteTree
import WNGeometryWallEllipticity

/-! If both signed poles of a cyclic group lie on the same open side of
every translate of the cut, that cyclic group fixes an actual vertex of
the tree constructed from the cut. -/
namespace WellNestedWordProblem.Geometry.CyclicWallTree
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.RayBoundary Set MullerSchupp.NestedWallTree
open WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex
attribute [local instance] Electric.Combing.toGroup
variable {G T:Type} [GroupLaw G] {ev:T→G}
variable (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
local notation "X" => Boundary (wordDistance m) (1:G)
local notation "α" => boundaryAction m C hyp

theorem translated_power_votes {d:G} (r s:X) (inj:Function.Injective (fun k:Int=>d^k))
    (positive:Shadows m (repr r) (fun n=>d^n)) (negative:Shadows m (repr s) (fun n=>d⁻¹^n))
    (a:G) (t:Triple X) (U:Set X) (op:IsOpen U) (hit:α a r∈U) :
    ∃N:Nat,∀n≥N,t.two (fun x=>α (a*d^n) x∈U) := by
  classical
  let _ : T2Space X := hausdorff_boundary m C hyp
  let D:Set X := {t.a,t.b,t.c} \ {s}
  have closed:IsClosed D := (Set.Finite.subset (((finite_singleton t.c).insert t.b).insert t.a) Set.sdiff_subset).isClosed
  have away:s∈Dᶜ := by simp [D]
  have majority:t.two (·∈D) := by
    by_cases sa:t.a=s
    · right; right
      exact ⟨⟨by simp,by simpa [←sa] using t.ab.symm⟩,⟨by simp,by simpa [←sa] using t.ac.symm⟩⟩
    by_cases sb:t.b=s
    · right; left
      exact ⟨⟨by simp,sa⟩,⟨by simp,by simpa [←sb] using t.bc.symm⟩⟩
    · left; exact ⟨⟨by simp,sa⟩,⟨by simp,sb⟩⟩
  obtain ⟨N,all⟩:=north_south m C hyp r s inj positive negative ((α a) ⁻¹' U) Dᶜ
    (op.preimage (α a).continuous) hit closed.isOpen_compl away
  refine ⟨N,fun n hn=>t.mono (fun x (hx:x∈D)=>?_) majority⟩
  rw [map_mul,Homeomorph.mul_apply]
  exact all n hn x (fun outside=>outside hx)

theorem fixed_of_unseparated_poles {d:G} (r s:X) (inj:Function.Injective (fun k:Int=>d^k))
    (positive:Shadows m (repr r) (fun n=>d^n)) (negative:Shadows m (repr s) (fun n=>d⁻¹^n))
    {p q:X} (S:BoundarySides p q) (t:Triple X)
    (same:∀a:G,(α a r∈S.left ∧ α a s∈S.left) ∨ (α a r∈S.right ∧ α a s∈S.right))
    {raw:∀g u:G,Compatible {x:G | vote m C hyp t S.left (g*x)=true}
        {x:G | vote m C hyp t S.left (u*x)=true}}
    (I:Invariant (system (vote m C hyp t S.left) raw)) :
    ∃v:Vertex (system (vote m C hyp t S.left) raw),move I d v=v := by
  classical
  have reverse:Function.Injective (fun k:Int=>d⁻¹^k):=by intro i j h; exact inj (by simpa using h)
  have reversePos:Shadows m (repr r) (fun n=>(d⁻¹)⁻¹^n):=by simpa only [inv_inv] using positive
  apply fixed_of_same_tails I d
  rintro ⟨_,a,rfl⟩
  have both (U:Set X) (op:IsOpen U) (hr:α a r∈U) (hs:α a s∈U) :
      ∃N:Nat,∀n≥N,t.two (fun x=>α (a*d^n) x∈U) ∧ t.two (fun x=>α (a*d⁻¹^n) x∈U) := by
    obtain ⟨K,fw⟩:=translated_power_votes m C hyp r s inj positive negative a t U op hr
    obtain ⟨L,bw⟩:=translated_power_votes m C hyp s r reverse negative reversePos a t U op hs
    exact ⟨max K L,fun n hn=>⟨fw n ((Nat.le_max_left ..).trans hn),bw n ((Nat.le_max_right ..).trans hn)⟩⟩
  let f:=vote m C hyp t S.left
  rcases same a with hh|hh
  · obtain ⟨N,stable⟩:=both S.left S.openLeft hh.1 hh.2
    refine ⟨true ^^ f a,N,fun n hn=>?_⟩
    obtain ⟨pos,neg⟩:=stable n hn
    change (f (a*d^n) ^^ f a)=_ ∧ (f (a*d⁻¹^n) ^^ f a)=_
    simp only [f,vote,decide_eq_true pos,decide_eq_true neg, and_self]
  · obtain ⟨N,stable⟩:=both S.right S.openRight hh.1 hh.2
    refine ⟨false ^^ f a,N,fun n hn=>?_⟩
    obtain ⟨pos,neg⟩:=stable n hn
    have off (g:G) (right:t.two (fun x=>α g x∈S.right)):¬t.two (fun x=>α g x∈S.left) :=
      (t.not_two _).mpr (t.mono (fun x (hx:α g x∈S.right) hl=>Set.disjoint_left.mp S.disjoint hl hx) right)
    change (f (a*d^n) ^^ f a)=_ ∧ (f (a*d⁻¹^n) ^^ f a)=_
    simp only [f,vote,decide_eq_false (off _ pos),decide_eq_false (off _ neg), and_self]

#print axioms fixed_of_unseparated_poles
end WellNestedWordProblem.Geometry.CyclicWallTree
