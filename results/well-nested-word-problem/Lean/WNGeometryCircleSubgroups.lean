import WNGeometryCircleSubsets
import WNGeometryOneEndedLimit
import WNGeometryCyclicLimitPoints
import WNGrushkoOneEnded
import WNLocallyQuasiconvexGroup
import Mathlib.Algebra.Group.Ext

/-! Every finitely generated infinite-index subgroup with a finite-index
torsion-free subgroup is virtually free when the ambient well-nested
group has circle boundary. The proof uses ambient limits of one-ended
subgroups without a convergence-group recognition theorem. -/
namespace WellNestedWordProblem.Classification
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.RayBoundary WellNestedWordProblem.Geometry.Quasiconvex WNPlane Set
open MullerSchupp.CenterGeometry (Marking)
open MullerSchupp.GroupComparisons (GroupLaw)

def boundaryLimitOfSet {G T:Type} [GroupLaw G] {ev:T→G} (m:Marking ev) (S:Set G):Set (Boundary (wordDistance m) GroupLaw.one):=
  {z | ∃B:Nat,∀n:Nat,∃h∈S,(wordDistance m).d ((repr z).pt n) h≤B}

private theorem disconnected_contradiction {G J T U:Type} [GroupLaw G] [GroupLaw J] [s:Group G] [t:Group J]
    {ev:T→G} {v:U→J} (m:Marking ev) (n:Marking v) (sG:s=Electric.Combing.toGroup G) (sJ:t=Electric.Combing.toGroup J)
    (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
    (V:Subgroup G) (td:IsTotallyDisconnected (boundaryLimitOfSet m (V:Set G))) (f:J→*G) (inj:Function.Injective f) (into:f.range≤V)
    (ends:OneEnded v) (j:J) (cyc:Function.Injective (fun z:Int=>f j^z)) (R L:Nat)
    (qJ:SetConvex (wordDistance m) (f.range:Set G) R)
    (qC:SetConvex (wordDistance m) (Subgroup.zpowers (f j):Set G) L):False:=by
  subst s; subst t
  let _ : Group G:=Electric.Combing.toGroup G
  let _ : Group J:=Electric.Combing.toGroup J
  obtain ⟨p,pa,q,qa,apart⟩:=two_cyclic_limit_points m C hyp (f j) cyc L qC
  change IsTotallyDisconnected (limitSet m V) at td
  have con:=one_ended_limit_set m C hyp n f inj ends R qJ
  have small:=td _ (limit_mono m into) con
  have inc:Subgroup.zpowers (f j)≤f.range:=Subgroup.zpowers_le.mpr ⟨j,rfl⟩
  exact apart (small (limit_mono m inc pa) (limit_mono m inc qa))

attribute [local instance] WNPlane.projectInstance
variable {G T:Type} [Group G] {ev:T→G}
variable (m:Marking ev) (wp:WellNestedMCFG.IsWellNestedMCFL {w | MullerSchupp.GrammarDifferences.read ev w=1})
variable (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
local notation "X" => Boundary (wordDistance m) (1:G)

include wp hyp in
theorem disconnected_limit_virtually_free (V:Subgroup G) (fg:V.FG)
    (td:IsTotallyDisconnected (boundaryLimitOfSet m (V:Set G)))
    (N:Subgroup V) [N.FiniteIndex] (tf:∀x∈N,IsOfFinOrder x→x=1):
    ∃F:Subgroup V,F.FiniteIndex ∧ IsFreeGroup F:=by
  classical
  let _ : Group.FG V:=(Group.fg_iff_subgroup_fg _).mpr fg
  have groupwp:HasWellNestedWordProblem G:=(hasWellNestedWordProblem_iff_isWellNestedMCFL (TreeAdjoiningLanguages.MonoidWordMarking.ofSymmetric m)).mpr wp
  have vwp:=word_problem_of_embedding groupwp V.subtype V.subtype_injective
  by_contra bad
  obtain ⟨J,grp,f,inj,fgJ,infJ,_,nt,_,ends⟩:=finite_index_one_ended N tf vwp bad
  let e:=V.subtype.comp f
  have ei:Function.Injective e:=V.subtype_injective.comp inj
  obtain ⟨j,jn⟩:=exists_ne (1:J)
  have ci:Function.Injective (fun k:Int=>j^k):=injective_zpow_iff_not_isOfFinOrder.mpr (fun t=>jn (nt j t))
  have power:Function.Injective (fun z:Int=>e j^z):=by intro a b h; apply ci; apply ei; simpa only [map_zpow] using h
  obtain ⟨U,gen,⟨sm⟩⟩:=fg_marking J
  let n:=TreeAdjoiningLanguages.MonoidWordMarking.symmetrize sm
  have sub:e.range≤V:=by rintro x ⟨a,rfl⟩; exact (f a).property
  have efg:e.range.FG:=(Group.fg_iff_subgroup_fg _).mp inferInstance
  have cfg:(Subgroup.zpowers (e j)).FG:=⟨{e j},by simp [Subgroup.zpowers_eq_closure]⟩
  obtain ⟨R,qj⟩:=locally_quasiconvex m wp _ efg
  obtain ⟨L,qc⟩:=locally_quasiconvex m wp _ cfg
  exact disconnected_contradiction m n (Group.ext rfl) (Group.ext rfl) C hyp V td e ei sub (ends n) j power R L qj qc

theorem circle_limit_td {G T:Type} [GroupLaw G] [s:Group G] {ev:T→G} (m:Marking ev)
    (eq:s=Electric.Combing.toGroup G) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
    (circle:Boundary (wordDistance m) GroupLaw.one≃ₜCircle) (V:Subgroup G) (idx:¬V.FiniteIndex)
    (Q:Nat) (qv:SetConvex (wordDistance m) (V:Set G) Q):IsTotallyDisconnected (boundaryLimitOfSet m (V:Set G)):=by
  subst s
  let _ : Group G:=Electric.Combing.toGroup G
  let Z:=Boundary (wordDistance m) (1:G)
  let world:Z≃ₜAddCircle (2:ℝ):=circle.trans (AddCircle.homeomorphCircle (show (2:ℝ)≠0 by norm_num)).symm
  let _ : ConnectedSpace Z:=world.connectedSpace_iff.mpr inferInstance
  let _ : Nontrivial Circle:=⟨⟨1,-1,fun h=>by
    have eq:=congrArg (fun x:Circle=>(x:ℂ)) h;norm_num at eq⟩⟩
  let _ : Nontrivial Z:=circle.symm.injective.nontrivial
  exact dense_compl_circle circle (limitSet m V) (empty_interior_limit m C hyp V Q qv idx)

include wp hyp in
theorem circle_subgroup_virtually_free (circle:X≃ₜCircle) (V:Subgroup G) (fg:V.FG) (idx:¬V.FiniteIndex)
    (N:Subgroup V) [N.FiniteIndex] (tf:∀x∈N,IsOfFinOrder x→x=1):
    ∃F:Subgroup V,F.FiniteIndex ∧ IsFreeGroup F:=by
  obtain ⟨Q,qv⟩:=locally_quasiconvex m wp _ fg
  exact disconnected_limit_virtually_free m wp C hyp V fg (circle_limit_td m (Group.ext rfl) C hyp circle V idx Q qv) N tf

#print axioms disconnected_limit_virtually_free

#print axioms circle_subgroup_virtually_free
end WellNestedWordProblem.Classification
