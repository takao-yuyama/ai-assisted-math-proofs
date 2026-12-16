import WNGeometryRelativeElliptic
import WNGeometryWallOpposite

/-! For an actual cut system, crossing by the signed poles is exactly
the failure of ellipticity in the subdivided tree. -/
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

private theorem tail_vote {p q r s:X} (di:Function.Injective (fun j:Int=>d^j))
    (dr:Shadows m (repr r) (fun n=>d^n)) (ds:Shadows m (repr s) (fun n=>d⁻¹^n))
    (S:BoundarySides p q) (t:Triple X) (a:G) (hit:α a r∈S.left∪S.right) :
    ∃(b:Bool) (N:Nat),(b=true ↔ α a r∈S.left) ∧ ∀n≥N,vote m C hyp t S.left (a*d^n)=b := by
  classical
  rcases hit with pos|neg
  · obtain ⟨N,e⟩:=translated_power_votes m C hyp r s di dr ds a t S.left S.openLeft pos
    exact ⟨true,N,⟨fun _=>pos,fun _=>rfl⟩,fun n hn=>decide_eq_true (e n hn)⟩
  · obtain ⟨N,e⟩:=translated_power_votes m C hyp r s di dr ds a t S.right S.openRight neg
    have outside:α a r∉S.left:=fun h=>Set.disjoint_left.mp S.disjoint h neg
    refine ⟨false,N,⟨fun f=>by contradiction,fun h=>(outside h).elim⟩,?_⟩
    intro n hn; apply decide_eq_false
    exact (t.not_two _).mpr (t.mono (fun x (hx:α (a*d^n) x∈S.right) hl=>Set.disjoint_left.mp S.disjoint hl hx) (e n hn))

theorem opposite_votes {p q r s:X} (di:Function.Injective (fun j:Int=>d^j))
    (dr:Shadows m (repr r) (fun n=>d^n)) (ds:Shadows m (repr s) (fun n=>d⁻¹^n))
    (S:BoundarySides p q) (t:Triple X) (a:G) (cross:Straddles S (α a '' ({r,s}:Set X))) :
    ∃(b:Bool) (N:Nat),∀n≥N,vote m C hyp t S.left (a*d^n)=b ∧ vote m C hyp t S.left (a*d⁻¹^n)=!b := by
  classical
  have ii:Function.Injective (fun j:Int=>d⁻¹^j):=by intro i j e; exact di (by simpa using e)
  have rev:Shadows m (repr r) (fun n=>(d⁻¹)⁻¹^n):=by simpa only [inv_inv] using dr
  have left:α a r∈S.left ∨ α a s∈S.left:=by
    obtain ⟨_,⟨z,hz,rfl⟩,zL⟩:=cross.1
    rcases (show z=r ∨ z=s from hz) with rfl|rfl; exact Or.inl zL; exact Or.inr zL
  have right:α a r∈S.right ∨ α a s∈S.right:=by
    obtain ⟨_,⟨z,hz,rfl⟩,zR⟩:=cross.2
    rcases (show z=r ∨ z=s from hz) with rfl|rfl; exact Or.inl zR; exact Or.inr zR
  have cases : (α a r∈S.left ∧ α a s∈S.right) ∨ (α a r∈S.right ∧ α a s∈S.left) := by
    rcases left with l|l <;> rcases right with r|r
    · exact (Set.disjoint_left.mp S.disjoint l r).elim
    · exact Or.inl ⟨l,r⟩
    · exact Or.inr ⟨r,l⟩
    · exact (Set.disjoint_left.mp S.disjoint l r).elim
  obtain ⟨u,K,ru,pos⟩:=tail_vote m C hyp di dr ds S t a (cases.imp And.left And.left)
  obtain ⟨v,L,sv,neg⟩:=tail_vote m C hyp ii ds rev S t a ((cases.imp And.right And.right).symm)
  have uv:u≠v:=by
    intro eq; rw [←eq] at sv
    rcases cases with l|r
    · exact Set.disjoint_left.mp S.disjoint (sv.mp (ru.mpr l.1)) l.2
    · exact Set.disjoint_left.mp S.disjoint (ru.mp (sv.mpr r.2)) r.1
  have bits:v=!u:=(show ∀u v:Bool,u≠v → v=!u by decide) _ _ uv
  exact ⟨u,K+L,fun n hn=>⟨pos _ (by omega),(neg _ (by omega)).trans bits⟩⟩

theorem crossing_nonelliptic {p q r s:X} (di:Function.Injective (fun j:Int=>d^j))
    (dr:Shadows m (repr r) (fun n=>d^n)) (ds:Shadows m (repr s) (fun n=>d⁻¹^n))
    (S:BoundarySides p q) (t:Triple X) (a:G) (cross:Straddles S (α a '' ({r,s}:Set X)))
    {raw:∀g u:G,Compatible {x:G | vote m C hyp t S.left (g*x)=true} {x:G | vote m C hyp t S.left (u*x)=true}}
    (I:Invariant (system (vote m C hyp t S.left) raw)) :
    ¬∃v,(subdivide (action I)).act d v=v := by
  classical
  obtain ⟨u,N,opposite⟩:=opposite_votes m C hyp di dr ds S t a cross
  let f:=vote m C hyp t S.left
  let w:=atWall f a
  let A:=action I
  have no:¬∃x,A.act (d^2) x=x := by
    apply no_fixed_of_opposite_tails I (d^2) w (u ^^ f a) N
    intro n hn
    change (f (a*(d^2)^n) ^^ f a)=_ ∧ (f (a*((d^2)⁻¹)^n) ^^ f a)=_
    have p:f (a*d^(2*n))=u:=(opposite _ (by omega)).1
    have q:f (a*d⁻¹^(2*n))=!u:=(opposite _ (by omega)).2
    rw [←pow_mul,←inv_pow,←pow_mul,p,q]
    cases u <;> cases f a <;> decide
  rintro ⟨x,fx⟩
  cases x with
  | inl y =>
    have one:d∈fixes A y:=Sum.inl.inj fx
    exact no ⟨y,(fixes A y).pow_mem one 2⟩
  | inr e =>
    have ef:moveEdge A d e=e:=Sum.inr.inj fx
    rcases (fixed_midpoint A e d).mp ef with direct|rev
    · exact no ⟨e.val,(fixes A e.val).pow_mem direct.1 2⟩
    · apply no; refine ⟨e.val,?_⟩; rw [pow_two,act_mul,rev.1,rev.2]

theorem elliptic_iff_no_crossing {p q r s:X} (pq:p≠q) (hi:Function.Injective (fun j:Int=>h^j))
    (hp:Shadows m (repr p) (fun n=>h^n)) (hq:Shadows m (repr q) (fun n=>h⁻¹^n))
    (di:Function.Injective (fun j:Int=>d^j))
    (dr:Shadows m (repr r) (fun n=>d^n)) (ds:Shadows m (repr s) (fun n=>d⁻¹^n))
    (S:BoundarySides p q) (t:Triple X) (orb:∀u:G,Compatible S.left (α u '' S.left))
    (st:∀k:Int,∀x,α (h^k) x∈S.left ↔ x∈S.left)
    (rich:∀F:Finset (Schreier.Vertex h),∀b:Bool,∃g:G,Schreier.vertex h g∉F ∧ vote m C hyp t S.left g=b) :
    let I:=invariant (vote m C hyp t S.left) (vote_stable m C hyp S.left st t)
      (vote_raw m C hyp S.left orb t) m (vote_small m C hyp hi hp hq S t)
    (∃v,(subdivide (action I)).act d v=v) ↔ ∀a:G,¬Straddles S (α a '' ({r,s}:Set X)) := by
  let I:=invariant (vote m C hyp t S.left) (vote_stable m C hyp S.left st t)
    (vote_raw m C hyp S.left orb t) m (vote_small m C hyp hi hp hq S t)
  constructor
  · intro holds a cross; exact crossing_nonelliptic m C hyp di dr ds S t a cross I holds
  · intro clear
    exact (elliptic_or_straddles m C hyp pq hi hp hq di dr ds S t orb st rich).resolve_right
      (fun ⟨a,cross⟩=>clear a cross)

#print axioms elliptic_iff_no_crossing
#print axioms crossing_nonelliptic
end WellNestedWordProblem.Geometry.CyclicWallTree
