import WNBassCylinderStabilizers
import WNGeometryTreeCenter
import WNPlaneCyclicIndex

namespace WellNestedWordProblem.BassSerre.Cylinders
open MullerSchupp.GroupTree MullerSchupp.GroupTreeSubdivision WNPlane.FreeFactors WellNestedWordProblem.BassSerre.CyclicVertex
open WellNestedMCFG MullerSchupp.GrammarDifferences TreeAdjoiningLanguages.MonoidWordMarking
attribute [local instance] WNPlane.projectInstance
variable {G V T:Type} [Group G] {t:Rooted V} {a:Action G V t} {ev:T→G}

theorem cyclic_elliptic (no:NoInversion a) (H:Subgroup G) [IsCyclic H]
    (x:H) (live:¬IsOfFinOrder x) (v:V) (fixed:(x:G)∈Fix a v):∃w:V,H≤Fix a w:=by
  let _ : (Subgroup.zpowers x).FiniteIndex:=WNPlane.finite_index_of_infinite_axis x live
  obtain ⟨y,spans⟩:=isCyclic_iff_exists_zpowers_eq_top.mp ‹IsCyclic H›
  obtain ⟨k,pos,_,member⟩:=(Subgroup.zpowers x).exists_pow_mem_of_index_ne_zero (Subgroup.FiniteIndex.index_ne_zero) y
  have within:Subgroup.zpowers x≤(Fix a v).subgroupOf H:=Subgroup.zpowers_le.mpr fixed
  have holds:(y:G)^k∈Fix a v:=within member
  have defs:WellNestedWordProblem.Geometry.Electric.Combing.toGroup G=(inferInstance:Group G):=Group.ext rfl
  have power:(letI:=WellNestedWordProblem.Geometry.Electric.Combing.toGroup G;(y:G)^k)=(y:G)^k:=
    congrArg (fun S:Group G=>letI:=S;(y:G)^k) defs
  obtain ⟨w,yfix⟩:=WellNestedWordProblem.Geometry.TreeSplitting.elliptic_of_period a (y:G) no k pos v (by rw [power];exact holds)
  refine ⟨w,fun z hz=>?_⟩
  have inY:(⟨z,hz⟩:H)∈Subgroup.zpowers y:=by rw [spans];trivial
  obtain ⟨j,hj⟩:=inY
  have eq:(y:G)^j=z:=congrArg Subtype.val hj
  exact eq ▸ (Fix a w).zpow_mem (show (y:G)∈Fix a w from yfix) j

variable (live:LiveEdges a) (cyclic:CyclicEdges a)
variable (m:Marking ev) (wp:IsWellNestedMCFL {w | read ev w=1})
local notation "A" => cylinderAction live cyclic m wp

/-- Passing to the actual tree of cylinders preserves the elliptic
subgroups. A cyclic center stabilizer contains an infinite subgroup
fixing an edge of the old tree, hence has a global fixed vertex there. -/
theorem cylinder_elliptic_iff (no:NoInversion a) (tf:∀x:G,IsOfFinOrder x→x=1) (H:Subgroup G):
    (∃v,H≤Fix A v) ↔ ∃v,H≤Fix a v:=by
  constructor
  · rintro ⟨v,fixed⟩
    rcases v with v|c
    · exact ⟨v,fun h hh=>Sum.inl.inj (fixed hh)⟩
    obtain ⟨u,eq⟩:=c.property
    have name:cylinder t (direction live) u=c:=Subtype.ext eq
    have touch:Touches t (direction live) u.val c:=⟨u,name,Or.inl rfl⟩
    obtain ⟨z,inf,mem⟩:=seam_live live cyclic m wp u.val c touch
    let K:=Fix A (.inr c)
    let _ : IsCyclic K:=center_cyclic live cyclic m wp tf c
    let x:K:=⟨z,mem.2⟩
    have infinite:¬IsOfFinOrder x:=by
      intro finite
      obtain ⟨n,hn,hx⟩:=finite.exists_pow_eq_one
      exact (WNPlane.MapDirections.infinite_iff z).mp inf (isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,congrArg Subtype.val hx⟩)
    obtain ⟨v,all⟩:=cyclic_elliptic no K x infinite u.val (Sum.inl.inj mem.1)
    exact ⟨v,fixed.trans all⟩
  · rintro ⟨v,h⟩
    exact ⟨.inl v,fun g hg=>congrArg Sum.inl (h hg)⟩

#print axioms cylinder_elliptic_iff
end WellNestedWordProblem.BassSerre.Cylinders
