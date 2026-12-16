import WellNestedWordProblem.MalnormalSpecialQuotients.BoundedIncidence
import WellNestedWordProblem.MalnormalSpecialQuotients.BoundedForestAction
import WellNestedWordProblem.MalnormalSpecialQuotients.PeripheralIntersection
import Mathlib.Algebra.Group.Action.Sum

/-! The stabilizer of a component of the carrier forest contains
every peripheral group whose intersection with it is infinite.
The action and its two colour classes are explicit. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ClusterAction
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts WellNestedWordProblem.MalnormalSpecialQuotients.Superconvex SimpleGraph
attribute [local instance] Classical.propDecidable
noncomputable section
variable {G V A B:Type} [Group G] [MulAction G V] [MulAction G A] [MulAction G B]
variable {D:Distance V} {C Q M:Nat} (d:Arrangement D A B C Q M)

structure Equivariant : Prop where
  black:∀g:G,∀a:A,∀x∈d.black a,g•x∈d.black (g•a)
  red:∀g:G,∀b:B,∀x∈d.red b,g•x∈d.red (g•b)

variable (e:Equivariant (G:=G) d)
include e in
theorem adjacent (g:G) {u v:A⊕B} (h:(carrierGraph d).Adj u v):(carrierGraph d).Adj (g•u) (g•v):=by
  rcases u with a|b <;>rcases v with a'|b'
  · exact h.elim
  · obtain ⟨x,ha,hb⟩:=h;exact ⟨g•x,e.black g a x ha,e.red g b' x hb⟩
  · obtain ⟨x,ha,hb⟩:=h;exact ⟨g•x,e.black g a' x ha,e.red g b x hb⟩
  · exact h.elim

include e in
theorem moved (g:G) {u v:A⊕B} (h:(carrierGraph d).Reachable u v):(carrierGraph d).Reachable (g•u) (g•v):=by
  let f:carrierGraph d→g carrierGraph d:=⟨(g•·),fun z=>adjacent d e g z⟩
  exact h.map f

def stabilizer (v:A⊕B):Subgroup G where
  carrier:={g|(carrierGraph d).Reachable v (g•v)}
  one_mem':=by simp
  mul_mem' {g h} hg hh:=by change (carrierGraph d).Reachable v ((g*h)•v);rw [mul_smul];exact hg.trans (moved d e g hh)
  inv_mem' {g} hg:=by
    change (carrierGraph d).Reachable v (g⁻¹•v)
    simpa only [inv_smul_smul] using (moved d e g⁻¹ hg).symm

theorem fixed_stabilizes (v w:A⊕B) (path:(carrierGraph d).Reachable v w):
    MulAction.stabilizer G w≤stabilizer d e v:=by
  intro g h
  change g•w=w at h
  have p:=moved d e g path
  rw [h] at p
  exact path.trans p.symm

theorem black_nonempty (a b:A) (present:(d.black a).Nonempty) (path:(carrierGraph d).Reachable (.inl a) (.inl b)):
    (d.black b).Nonempty:=by
  by_cases eq:a=b
  · exact eq ▸ present
  obtain ⟨v,touch⟩:=adjacent_of_reached path.symm (fun h=>eq (Sum.inl.inj h.symm))
  obtain ⟨c,rfl⟩:=other_right b touch
  obtain ⟨x,h,_⟩:=touch
  exact ⟨x,h⟩

theorem component_full (geo:Geodesic D) (hyp:Rips.FourPoint D C) (o:V)
    (iso:∀g:G,∀x y:V,D.d (g•x) (g•y)=D.d x y)
    (proper:∀R:Nat,{x:V|D.d o x≤R}.Finite) (properOrbit:∀R:Nat,{g:G|D.d o (g•o)≤R}.Finite)
    (M0:2*(Q+4*C)≤M) (N:Nat) (spread:∀a b,a≠b→∀x∈d.black a,∀y∈d.black b,2*allowance C Q M+max N (3*C)<D.d x y)
    (overlap:∀a b,a≠b→OverlapBound D (d.red a) (d.red b) (Q+8*C) N)
    (blackConv:∀a,∀p:Arc D,p.first∈d.black a→p.last∈d.black a→∀i≤p.n,p.v i∈d.black a)
    (redSuper:∀b,ContainsLines D (d.red b)) (cosets:∀b c:B,Infinite (MulAction.stabilizer G b⊓MulAction.stabilizer G c:Subgroup G)→b=c)
    (coBlack:∀a,∃r:Nat,d.black a⊆orbitNear (D:=D) o (MulAction.stabilizer G a) r)
    (coRed:∀b,∃r:Nat,d.red b⊆orbitNear (D:=D) o (MulAction.stabilizer G b) r)
    (a:A) (Y:B) (pa:(d.black a).Nonempty) (py:(d.red Y).Nonempty)
    (big:Infinite (MulAction.stabilizer G Y⊓stabilizer d e (.inl a):Subgroup G)):
    MulAction.stabilizer G Y≤stabilizer d e (.inl a):=by
  classical
  let P:=MulAction.stabilizer G Y
  let L:=P⊓stabilizer d e (.inl a)
  let root:A⊕B:=.inl a
  obtain ⟨x,hx⟩:=pa
  obtain ⟨y,hy⟩:=py
  let R:=D.d x y
  have bound (g:L):(carrierGraph d).dist root (g.val•root)≤2*(2*(R+8*C)+4):=by
    have same:g.val•Y=Y:=g.property.1
    have gy:g.val•y∈d.red Y:=same ▸ e.red g.val Y y hy
    exact incidence_distance d M0 N spread overlap geo hyp Y R x (g.val•x) hx (e.black _ _ _ hx)
      ⟨y,hy,le_rfl⟩ ⟨g.val•y,gy,(iso _ _ _).le⟩ g.property.2
  obtain ⟨node,seen,fix⟩:=TreeCenter.fixed_in_component (G:=L) (carrierGraph d) (incidence_forest d geo hyp)
      (fun g _ _ h=>adjacent d e g.val h) (fun g v=>by cases v <;> exact id)
      root _ bound (fun g=>g.property.2)
  have sub {H:Subgroup G} (inc:L≤H):Infinite H:=Infinite.of_injective (Subgroup.inclusion inc) (Subgroup.inclusion_injective inc)
  have done:(carrierGraph d).Reachable root (.inr Y):=by
    cases node with
    | inl b=>
      let H:=MulAction.stabilizer G b
      have large:Infinite (H⊓P:Subgroup G):=sub (fun g hg=>⟨Sum.inl.inj (fix ⟨g,hg⟩),hg.1⟩)
      obtain ⟨r,hr⟩:=coBlack b
      obtain ⟨s,hs⟩:=coRed Y
      obtain ⟨z,hz,zy⟩:=convex_meets_peripheral o iso properOrbit proper geo C Q hyp H P large (d.black b) (d.red Y)
        (black_nonempty d a b ⟨x,hx⟩ seen) ⟨y,hy⟩
        (fun g h x hx=>by have eq:g•b=b:=h;exact eq ▸ e.black g b x hx)
        (fun g h x hx=>by have eq:g•Y=Y:=h;exact eq ▸ e.red g Y x hx)
        (blackConv b) (d.red_convex Y) (redSuper Y) r s hr hs
      exact seen.trans (show (carrierGraph d).Adj (.inl b) (.inr Y) from ⟨z,hz,zy⟩).reachable
    | inr b=>
      have eq:b=Y:=cosets b Y (sub (fun g hg=>⟨Sum.inr.inj (fix ⟨g,hg⟩),hg.1⟩))
      exact eq ▸ seen
  exact fun g h=>fixed_stabilizes d e root (.inr Y) done (congrArg Sum.inr (show g•Y=Y from h))

#print axioms component_full
end
end WellNestedWordProblem.MalnormalSpecialQuotients.ClusterAction
