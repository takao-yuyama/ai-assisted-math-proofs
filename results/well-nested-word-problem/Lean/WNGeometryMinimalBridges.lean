import WNGeometryCyclicPieces
import Mathlib.Order.Zorn

/-! Minimal closed connected bridges between two given points of a
compact Hausdorff continuum, using nested intersections and Zorn. -/
namespace WellNestedWordProblem.Geometry.RayBoundary
open Set
variable {X:Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]

theorem compact_inter_connected {I:Type} [Nonempty I] (F:I→Set X)
    (directed:Directed (· ⊇ ·) F) (cl:∀i,IsClosed (F i)) (conn:∀i,IsPreconnected (F i)):
    IsPreconnected (⋂i,F i):=by
  classical
  let K:=⋂i,F i
  apply (isPreconnected_iff_subset_of_fully_disjoint_closed (isClosed_iInter cl)).mpr
  intro a b ac bc cover dis
  obtain ⟨u,v,uo,vo,au,bv,sep⟩:=normal_separation ac bc dis
  obtain ⟨j,within⟩:=exists_subset_nhds_of_isCompact directed (fun i=>(cl i).isCompact)
    (mem_nhdsSet_iff_exists.mpr ⟨u∪v,uo.union vo,cover.trans (union_subset_union au bv),Subset.rfl⟩)
  have hj:F j∩(u∩v)=∅:=by rw [sep.inter_eq,inter_empty]
  rcases isPreconnected_iff_subset_of_disjoint.mp (conn j) u v uo vo within hj with left|right
  · exact Or.inl (fun x hx=>(cover hx).resolve_right (fun xb=>disjoint_left.mp sep (left (iInter_subset F j hx)) (bv xb)))
  · exact Or.inr (fun x hx=>(cover hx).resolve_left (fun xa=>disjoint_left.mp sep (au xa) (right (iInter_subset F j hx))))

def Bridge (p q:X) (K:Set X):Prop:=IsClosed K ∧ IsPreconnected K ∧ p∈K ∧ q∈K

theorem minimal_bridge {p q:X} {U:Set X} (bridge:Bridge p q U):
    ∃K⊆U,Minimal (Bridge p q) K:=by
  classical
  apply zorn_superset_nonempty {K:Set X | Bridge p q K} _ U bridge
  intro c all chain inhabited
  let _ : Nonempty c:=inhabited.to_subtype
  let F (z:c):Set X:=z
  have d:Directed (· ⊇ ·) F:=by
    intro i j
    by_cases eq:i.val=j.val
    · exact ⟨i,Subset.rfl,by rw [show F i=F j from eq]⟩
    rcases chain i.property j.property eq with le|ge
    · exact ⟨i,Subset.rfl,le⟩
    · exact ⟨j,ge,Subset.rfl⟩
  have prop (i:c):Bridge p q (F i):=all i.property
  exact ⟨⋂i,F i,⟨isClosed_iInter (fun i=>(prop i).1),compact_inter_connected F d
    (fun i=>(prop i).1) (fun i=>(prop i).2.1),mem_iInter.mpr (fun i=>(prop i).2.2.1),
    mem_iInter.mpr (fun i=>(prop i).2.2.2)⟩,fun i hi=>iInter_subset F ⟨i,hi⟩⟩

#print axioms minimal_bridge
end WellNestedWordProblem.Geometry.RayBoundary
