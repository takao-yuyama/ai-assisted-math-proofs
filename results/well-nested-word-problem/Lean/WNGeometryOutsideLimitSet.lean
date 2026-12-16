import WNGeometryComponentLimitSet
import WNGeometryUnorderedComponents

/-! A distinct crossing component forces the original component limit
set into a proper closed side. Its subgroup has infinite index. -/
namespace WellNestedWordProblem.Geometry.RayBoundary
open Set
variable {F Y:Type} [Group F] [TopologicalSpace Y]
variable (α:F→*Y≃ₜY)

theorem orbit_union_paths (A:PoleCut Y):
    ⋃₀ crossingComponent α A.p A.q=
      {z | ∃j,Relation.EqvGen (sameOrLinked (fun k=>A.map (α k))) 1 j ∧ z∈(A.map (α j)).points}:=by
  ext z
  constructor
  · rintro ⟨_,⟨j,path,rfl⟩,mem⟩
    exact ⟨j,pairStep_unordered α A ▸ path,(A.map_points _).symm ▸ mem⟩
  · rintro ⟨j,path,mem⟩
    exact ⟨_,⟨j,(pairStep_unordered α A).symm ▸ path,rfl⟩,(show (A.map (α j)).points=orbitPoints α A.p A.q j from A.map_points _) ▸ mem⟩

theorem distinct_orbit_side [T1Space Y] [LocallyConnectedSpace Y] (A:PoleCut Y) (a:F)
    (outside:a∉componentGroup α A.p A.q)
    (rigid:∀k:F,orbitPoints α A.p A.q k=A.points ∨ Disjoint (orbitPoints α A.p A.q k) A.points):
    ∃v:Y,⋃₀ crossingComponent α A.p A.q⊆connectedComponentIn (orbitPoints α A.p A.q a)ᶜ v ∧
      closure (⋃₀ crossingComponent α A.p A.q)≠univ:=by
  let P:=fun k:F=>A.map (α k)
  have shape (j:F):(P j).points=orbitPoints α A.p A.q j:=A.map_points _
  have no:¬Relation.EqvGen (sameOrLinked P) 1 a:=by
    rw [←pairStep_unordered α A,path_component_group]; simpa using outside
  have apart (j:F) (path:Relation.EqvGen (sameOrLinked P) 1 j):Disjoint (P j).points (P a).points:=by
    have e:α j '' orbitPoints α A.p A.q (j⁻¹*a)=orbitPoints α A.p A.q a:=by rw [image_orbitPoints,mul_inv_cancel_left]
    rcases rigid (j⁻¹*a) with eq|dis
    · have z:(P j).points=(P a).points:=by rw [shape,shape,←e,eq]; rfl
      exact (no (.trans _ _ _ path (.rel _ _ (Or.inl z)))).elim
    · rw [shape,shape,←e]; exact (Set.disjoint_image_iff (α j).injective).mpr dis.symm
  have incl:=unordered_component_other_side P 1 a apart no
  rw [←orbit_union_paths α A] at incl
  let V:=(P a).pointsᶜ; let v:=(P 1).p; let D:=connectedComponentIn V v
  change ⋃₀ crossingComponent α A.p A.q⊆D at incl
  have op:IsOpen V:=((Set.finite_singleton (P a).q).insert (P a).p).isClosed.isOpen_compl
  have miss:∃w∈V,w∉D:=by
    by_contra! full
    have same:V=D:=Subset.antisymm full (connectedComponentIn_subset _ _)
    apply (P a).cut; change IsPreconnected V; rw [same]; exact isPreconnected_connectedComponentIn
  obtain ⟨w,inside,wd⟩:=miss
  let U:=connectedComponentIn V w
  have dis:Disjoint D U:=by
    apply disjoint_left.mpr; intro z hz hu; apply wd
    have eq:D=U:=(connectedComponentIn_eq hz).trans (connectedComponentIn_eq hu).symm
    rw [eq]; exact mem_connectedComponentIn inside
  refine ⟨v,?_,?_⟩
  · simpa only [←shape] using incl
  · intro full
    have bound:closure (⋃₀ crossingComponent α A.p A.q)⊆Uᶜ:=(op.connectedComponentIn (x:=w)).isClosed_compl.closure_subset_iff.mpr
      (fun z hz=>disjoint_left.mp dis (incl hz))
    exact bound (full.symm ▸ mem_univ w) (mem_connectedComponentIn inside)

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.Walls.Product
attribute [local instance] Electric.Combing.toGroup
variable {G T:Type} [GroupLaw G] {ev:T→G}
variable (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
local notation "X" => Boundary (wordDistance m) (1:G)
local notation "β" => boundaryAction m C hyp

theorem finite_index_full_limit (H:Subgroup G) [H.FiniteIndex]:limitSet m H=univ:=by
  classical
  let O:=wordDistance m
  let size (q:G⧸H):=O.d 1 q.out
  let _ : Finite (G⧸H):=Subgroup.finite_quotient_of_finiteIndex
  obtain ⟨B,all⟩:BddAbove (range size):=(Set.finite_range size).bddAbove
  apply eq_univ_iff_forall.mpr; intro p
  refine ⟨B,fun n=>?_⟩
  let x:=(repr p).pt n; let q:G⧸H:=QuotientGroup.mk x⁻¹
  have rep:(q.out:G⧸H)=((x⁻¹:G):G⧸H):=QuotientGroup.out_eq' q
  have lives:x*q.out∈H:=by simpa using H.inv_mem (QuotientGroup.eq.mp rep)
  refine ⟨x*q.out,lives,?_⟩
  have d:O.d x (x*q.out)=size q:=by simpa [size] using translated m x 1 q.out
  change O.d x (x*q.out)≤B; rw [d]; exact all ⟨q,rfl⟩

theorem grammar_crossing_component_dichotomy
    (wp:WellNestedMCFG.IsWellNestedMCFL {w | MullerSchupp.GrammarDifferences.read ev w=1})
    {g:G} {p q:X} (ne:p≠q) (gi:Function.Injective (fun z:Int=>g^z))
    (gp:Shadows m (repr p) (fun n=>g^n)) (gq:Shadows m (repr q) (fun n=>g⁻¹^n))
    (cut:¬IsPreconnected ({p,q}:Set X)ᶜ) [ConnectedSpace X] [LocallyConnectedSpace X] :
    let H:=componentGroup β p q
    let E:=⋃₀ crossingComponent β p q
    PairwiseCuts E ∧ closure E=limitSet m H ∧
      ((H=⊤ ∧ Dense E) ∨ (¬H.FiniteIndex ∧ closure E≠univ ∧
        ∀a∉H,∃v:X,E⊆connectedComponentIn (orbitPoints β p q a)ᶜ v)):=by
  classical
  let _ : T2Space X:=hausdorff_boundary m C hyp
  obtain ⟨left,right⟩:=rational_punctures m C hyp ne gi gp gq cut
  let A:PoleCut X:=⟨p,q,ne,cut,left,right⟩
  let H:=componentGroup β p q
  let E:=⋃₀ crossingComponent β p q
  have pair:PairwiseCuts E:=by
    change PairwiseCuts (⋃₀ crossingComponent β A.p A.q)
    rw [orbit_union_paths β A]; exact unordered_pairwise _ _
  have lim:=grammar_component_limit_set m C hyp wp ne gi gp gq cut
  refine ⟨pair,lim,?_⟩
  by_cases full:H=⊤
  · left; refine ⟨full,dense_iff_closure_eq.mpr ?_⟩
    change closure E=univ; rw [show closure E=limitSet m H from lim,full]
    exact finite_index_full_limit m ⊤
  · right
    have wall (a:G) (ha:a∉H):∃v:X,E⊆connectedComponentIn (orbitPoints β p q a)ᶜ v ∧ closure E≠univ:=
      distinct_orbit_side β A a ha (pole_pair_orbits m C hyp gi gp gq)
    obtain ⟨a,ha⟩:∃a:G,a∉H:=by
      by_contra! all; exact full (eq_top_iff.mpr (fun a _=>all a))
    have proper:closure E≠univ:=(wall a ha).choose_spec.2
    refine ⟨fun finite=>proper (lim.trans (@finite_index_full_limit _ _ _ _ m H finite)),proper,fun a ha=>?_⟩
    obtain ⟨v,vh,_⟩:=wall a ha; exact ⟨v,vh⟩

#print axioms grammar_crossing_component_dichotomy
end WellNestedWordProblem.Geometry.RayBoundary
