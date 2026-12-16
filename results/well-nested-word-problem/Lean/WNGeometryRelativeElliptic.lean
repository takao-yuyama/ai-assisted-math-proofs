import WNGeometryRelativeVotes
import WNGeometryTreeCenter
import WNGeometryCutEdgeOrbit
import WNGeometryStraddlingReps
import WNGeometryPairStabilizer

/-! A direction which acts nonelliptically on the actual tree of
boundary cuts must cross a translate of the cut. An endpoint shared
with the cutting direction is handled by the pair stabilizer. -/
namespace WellNestedWordProblem.Geometry.CyclicWallTree
open MullerSchupp.GroupTree MullerSchupp.GroupTreeSubdivision WellNestedWordProblem.Geometry.CyclicStabilizers WellNestedWordProblem.Geometry.TreeSplitting WellNestedWordProblem.Geometry.RayBoundary MullerSchupp.NestedWallTree
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open Set WellNestedWordProblem.Geometry.TriangleCore
attribute [local instance] Electric.Combing.toGroup
variable {G T:Type} [GroupLaw G] {ev:T→G} {h d:G}
variable (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
local notation "X" => Boundary (wordDistance m) (1:G)
local notation "α" => boundaryAction m C hyp

theorem aligned_power {p q:X} (ne:p≠q) (hi:Function.Injective (fun j:Int=>h^j))
    (hp:Shadows m (repr p) (fun n=>h^n)) (hq:Shadows m (repr q) (fun n=>h⁻¹^n))
    (a:G) (z:X) (held:α d z=z) (hit:α a z∈({p,q}:Set X)) :
    ∃n:Nat,0<n ∧ ∃k:Int,a*d^n*a⁻¹=h^k := by
  let P:=({p,q}:Set X)
  let g:=a*d*a⁻¹
  have fixed:α g (α a z)=α a z:=by
    simp only [g,map_mul,map_inv,Homeomorph.mul_apply,Homeomorph.inv_apply,Homeomorph.symm_apply_apply,held]
  have inH:g∈boundaryStab α P := by
    rcases pole_pair_orbits m C hyp hi hp hq g with equal|dis
    · exact equal
    · exact (Set.disjoint_left.mp dis ⟨α a z,hit,fixed⟩ hit).elim
  obtain ⟨hh,index⟩:=pole_stabilizer_index m C hyp hi ne hp hq
  let u:boundaryStab α P:=⟨g,inH⟩
  obtain ⟨n,hn,_,k,eq⟩:=(Subgroup.zpowers (⟨h,hh⟩:boundaryStab α P)).exists_pow_mem_of_index_ne_zero index.index_ne_zero u
  have gj:h^k=g^n:=congrArg Subtype.val eq
  refine ⟨n,hn,k,?_⟩
  exact (map_pow (MulAut.conj a) d n).trans gj.symm

theorem elliptic_or_straddles {p q r s:X} (pq:p≠q) (hi:Function.Injective (fun j:Int=>h^j))
    (hp:Shadows m (repr p) (fun n=>h^n)) (hq:Shadows m (repr q) (fun n=>h⁻¹^n))
    (di:Function.Injective (fun j:Int=>d^j))
    (dr:Shadows m (repr r) (fun n=>d^n)) (ds:Shadows m (repr s) (fun n=>d⁻¹^n))
    (S:BoundarySides p q) (t:Triple X) (orb:∀u:G,Compatible S.left (α u '' S.left))
    (st:∀k:Int,∀x,α (h^k) x∈S.left ↔ x∈S.left)
    (rich:∀F:Finset (Schreier.Vertex h),∀b:Bool,∃g:G,Schreier.vertex h g∉F ∧ vote m C hyp t S.left g=b) :
    let f:=vote m C hyp t S.left
    let I:=invariant f (vote_stable m C hyp S.left st t) (vote_raw m C hyp S.left orb t) m
      (vote_small m C hyp hi hp hq S t)
    let B:=subdivide (action I)
    (∃v,B.act d v=v) ∨ ∃a:G,Straddles S (α a '' ({r,s}:Set X)) := by
  classical
  let f:=vote m C hyp t S.left
  let stable:=vote_stable m C hyp S.left st t
  let small:=vote_small m C hyp hi hp hq S t
  let raw:=vote_raw m C hyp S.left orb t
  let I:=invariant f stable raw m small
  let A:=action I; let B:=subdivide A
  by_cases cross:∃a:G,Straddles S (α a '' ({r,s}:Set X))
  · exact Or.inr cross
  left
  have fixed_r:α d r=r:=fixed_shadow m C hyp r di dr
  have ii:Function.Injective (fun j:Int=>d⁻¹^j):=by intro i j e; exact di (by simpa using e)
  have fixed_s:α d s=s:=(fixes_power_iff m C hyp ii ds d).mpr ⟨1,by decide,by simp⟩
  by_cases overlap:∃a:G,∃z∈({r,s}:Set X),α a z∈({p,q}:Set X)
  · obtain ⟨a,z,hz,inP⟩:=overlap
    have held:α d z=z:=by rcases (show z=r ∨ z=s from hz) with rfl|rfl <;> assumption
    obtain ⟨n,hn,k,eq⟩:=aligned_power m C hyp pq hi hp hq a z held inP
    obtain ⟨x,y,_,_,base,_⟩:=cut_edge_orbit I m stable small rich
    have pin:a*d^n*a⁻¹∈fixes A x:=eq.symm ▸ (fixes A x).zpow_mem base.1 _
    have fx:(d^n)∈fixes A (A.act a⁻¹ x):=(conjugate_fixes A a _ x).mp pin
    exact elliptic_of_period B d (no_inversions A) n hn (Sum.inl (A.act a⁻¹ x)) (congrArg Sum.inl fx)
  have same (a:G):(α a r∈S.left ∧ α a s∈S.left) ∨ (α a r∈S.right ∧ α a s∈S.right):=by
    have inSide (z:X) (hz:z∈({r,s}:Set X)):α a z∈S.left ∪ S.right :=
      S.cover ▸ (show α a z∈({p,q}:Set X)ᶜ from fun bad=>overlap ⟨a,z,hz,bad⟩)
    have rh:r∈({r,s}:Set X):=by simp
    have sh:s∈({r,s}:Set X):=by simp
    rcases inSide r rh with l|l <;> rcases inSide s sh with u|u
    · exact Or.inl ⟨l,u⟩
    · exact (cross ⟨a,⟨_,⟨r,rh,rfl⟩,l⟩,⟨_,⟨s,sh,rfl⟩,u⟩⟩).elim
    · exact (cross ⟨a,⟨_,⟨s,sh,rfl⟩,u⟩,⟨_,⟨r,rh,rfl⟩,l⟩⟩).elim
    · exact Or.inr ⟨l,u⟩
  obtain ⟨x,fx⟩:=fixed_of_unseparated_poles m C hyp r s di dr ds S t same I
  exact ⟨Sum.inl x,congrArg Sum.inl fx⟩

#print axioms elliptic_or_straddles
end WellNestedWordProblem.Geometry.CyclicWallTree
