import WNGeometryConicalCut
import WNGeometryTripleVotes

/-! Singleton cuts of a continuum form compatible halfspaces whenever
their cut points differ. All complements are taken in the original
boundary, without assuming any punctured component is open. -/
namespace WellNestedWordProblem.Geometry.RayBoundary
open Set
variable {X:Type} [TopologicalSpace X]

structure SingletonCut (z:X) where
  left:Set X
  right:Set X
  leftClosed:IsClosed left
  rightClosed:IsClosed right
  cover:left∪right=univ
  seam:left∩right={z}
  leftOnly:rightᶜ.Nonempty
  rightOnly:leftᶜ.Nonempty

theorem exists_singleton_cut [T1Space X] (z:X) (cut:¬IsPreconnected ({z}:Set X)ᶜ):
    Nonempty (SingletonCut z):=by
  classical
  let Z:=({z}:Set X)ᶜ
  change ¬IsPreconnected Z at cut
  rw [isPreconnected_iff_subset_of_disjoint] at cut
  push Not at cut
  obtain ⟨u,v,uo,vo,cov,dis,missU,missV⟩:=cut
  let L:=(Z∩v)ᶜ;let R:=(Z∩u)ᶜ
  have zo:IsOpen Z:=isClosed_singleton.isOpen_compl
  have both:L∪R=univ:=by
    apply eq_univ_of_forall;intro t
    by_cases tu:t∈Z∩u
    · exact Or.inl (fun h=>Set.notMem_empty t (dis ▸ (show t∈Z∩(u∩v) from ⟨tu.1,tu.2,h.2⟩)))
    · exact Or.inr tu
  have pt:L∩R={z}:=by
    ext t;constructor
    · rintro ⟨av,au⟩
      by_contra no
      have tz:t∈Z:=no
      exact (cov tz).elim (fun h=>au ⟨tz,h⟩) (fun h=>av ⟨tz,h⟩)
    · rintro rfl;exact ⟨fun h=>h.1 rfl,fun h=>h.1 rfl⟩
  have left:Rᶜ.Nonempty:=by
    obtain ⟨t,tz,tv⟩:=not_subset.mp missV
    refine ⟨t,fun h=>h ⟨tz,(cov tz).resolve_right tv⟩⟩
  have right:Lᶜ.Nonempty:=by
    obtain ⟨t,tz,tu⟩:=not_subset.mp missU
    refine ⟨t,fun h=>h ⟨tz,(cov tz).resolve_left tu⟩⟩
  exact ⟨⟨L,R,(zo.inter vo).isClosed_compl,(zo.inter uo).isClosed_compl,both,pt,left,right⟩⟩

theorem SingletonCut.compatible [ConnectedSpace X] {a b:X} (A:SingletonCut a) (B:SingletonCut b) (ne:a≠b):
    Compatible A.rightᶜ B.rightᶜ:=by
  classical
  have bmiss:b∉A.left∩A.right:=fun h=>ne ((show b∈({a}:Set X) from A.seam ▸ h).symm)
  have part {L:Set X} (conn:IsPreconnected L) (miss:b∉L):L⊆B.right ∨ L⊆B.rightᶜ:=by
    have all:L⊆B.left∪B.right:=B.cover ▸ subset_univ _
    have dis:L∩(B.left∩B.right)=∅:=by rw [B.seam];exact Set.disjoint_iff_inter_eq_empty.mp (Set.disjoint_singleton_right.mpr miss)
    rcases isPreconnected_iff_subset_of_disjoint_closed.mp conn _ _ B.leftClosed B.rightClosed all dis with left|right
    · right;intro t tl tr
      have eq:t=b:=show t∈({b}:Set X) from B.seam ▸ (show t∈B.left∩B.right from ⟨left tl,tr⟩)
      exact miss (eq ▸ tl)
    · exact Or.inl right
  by_cases bl:b∈A.left
  · have br:b∉A.right:=fun h=>bmiss ⟨bl,h⟩
    have conn:=connected_singleton_side A.right A.left a A.rightClosed A.leftClosed ((union_comm ..).trans A.cover) ((inter_comm ..).trans A.seam)
    rcases part conn br with sub|opp
    · exact Or.inr (Or.inr (Or.inl (compl_subset_compl.mpr sub)))
    · right;right;right
      apply eq_univ_of_forall;intro t;by_cases tr:t∈A.right
      · exact Or.inr (opp tr)
      · exact Or.inl tr
  · have conn:=connected_singleton_side A.left A.right a A.leftClosed A.rightClosed A.cover A.seam
    have rl:A.rightᶜ⊆A.left:=fun t h=>(show t∈A.left∪A.right from A.cover ▸ mem_univ _).resolve_right h
    rcases part conn bl with sub|opp
    · exact Or.inl (Set.disjoint_left.mpr (fun t hA hB=>hB (sub (rl hA))))
    · exact Or.inr (Or.inl (rl.trans opp))

#print axioms exists_singleton_cut
#print axioms SingletonCut.compatible
end WellNestedWordProblem.Geometry.RayBoundary
