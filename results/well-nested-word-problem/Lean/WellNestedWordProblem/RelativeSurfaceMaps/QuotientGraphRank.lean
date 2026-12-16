import WellNestedWordProblem.RelativeSurfaceMaps.BassUniversal
import WellNestedWordProblem.RelativeSurfaceMaps.CoverRank
import GrushkoRank.Basic

namespace WellNestedWordProblem.RelativeSurfaceMaps.LeafQuotients
open MullerSchupp.GroupTree WNPlane WellNestedWordProblem.BassSerre WellNestedWordProblem.SurfaceGraph.Spanning Function
attribute [local instance] WNPlane.projectInstance
variable {G V:Type} [Group G] {t:Rooted V} {a:Action G V t} (d:Domain a)

/-- Collapsing all vertex groups maps the group onto the fundamental
group of the underlying graph. There is one free generator for every
edge outside the chosen spanning tree. -/
theorem quotient_graph (no:NoInversion a):
    ∃π:G→*FreeGroup {q // ¬Internal d q},Surjective π:=by
  classical
  let F:=FreeGroup {q // ¬Internal d q}
  let f:LabelFamily (Z:=F) d:=fun _=>1
  let s (q:EdgeClass a):F:=if h:Internal d q then 1 else FreeGroup.of ⟨q,h⟩
  have trivial (g:G) (v:V):twist d f g v=1:=by simp [BassSerre.twist,localValue,valueAt,f]
  have ok:Agreement f s:=by intro q g _;simp [forwardValue,trivial]
  obtain ⟨π,read,_⟩:=RigidCopies.realizes_agreement d f s no ok (fun q h=>by simp [s,h])
  refine ⟨π,MonoidHom.range_eq_top.mp (top_unique ?_)⟩
  rw [←FreeGroup.closure_range_of {q // ¬Internal d q}]
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨i,rfl⟩
  exact ⟨generator d i.val,(read.2 i.val).trans (by simp [s,i.property])⟩

include d in
/-- E - V + 1 for the physical quotient multigraph is bounded by the
minimum number of generators of the acting group. -/
theorem quotient_edge_bound [Group.FG G] [Fintype (Orbit a)] [Fintype (EdgeClass a)] (no:NoInversion a):
    Nat.card (EdgeClass a)+1≤Nat.card (Orbit a)+Group.rank G:=by
  classical
  obtain ⟨T,_,internal⟩:=RigidCopies.internal_spanning d
  have count:=euler T
  let names:{q // ¬inTree T q}≃{q // ¬Internal d q}:=Equiv.subtypeEquivRight (fun q=>not_congr (internal q))
  have same:=Nat.card_congr names
  let _:=Fintype.ofFinite {q // ¬Internal d q}
  obtain ⟨π,sur⟩:=quotient_graph d no
  have bound:=Group.rank_le_of_surjective π sur
  rw [MarshallHall.rank_freeGroup_finite,←Nat.card_eq_fintype_card] at bound
  rw [←Nat.card_eq_fintype_card,←Nat.card_eq_fintype_card,same] at count
  omega

#print axioms quotient_edge_bound
end WellNestedWordProblem.RelativeSurfaceMaps.LeafQuotients
