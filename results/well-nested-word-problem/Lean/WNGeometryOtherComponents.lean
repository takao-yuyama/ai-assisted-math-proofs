import WNGeometryDensePoles

/-! A different crossing component lies entirely in a single
complementary component of each cut pair of the first component. -/
namespace WellNestedWordProblem.Geometry.RayBoundary
open Set
variable {X I:Type} [TopologicalSpace X]

theorem component_on_one_side (P:I→PoleCut X) (i a:I)
    (apart:∀j,Relation.ReflTransGen (fun u v=>(P u).Linked (P v)) i j → Disjoint (P j).points (P a).points)
    (other:¬Relation.ReflTransGen (fun u v=>(P u).Linked (P v)) i a) :
    componentEnds P i⊆connectedComponentIn (P a).pointsᶜ (P i).p:=by
  classical
  let Y:=(P a).pointsᶜ
  let C (j:I):=connectedComponentIn Y (P j).p
  have living (j:I) (path:Relation.ReflTransGen (fun u v=>(P u).Linked (P v)) i j):(P j).points⊆C j:=by
    have sep:=apart j path
    have jp:(P j).p∈Y:=Set.disjoint_left.mp sep (by simp [PoleCut.points])
    have jq:(P j).q∈C j:=by
      by_contra out
      exact other (.tail path (show (P j).Linked (P a) from ⟨sep,out⟩))
    intro z hz; rcases (show z=(P j).p ∨ z=(P j).q from hz) with e|e
    · exact e.symm ▸ mem_connectedComponentIn jp
    · exact e.symm ▸ jq
  have same {j:I} (path:Relation.ReflTransGen (fun u v=>(P u).Linked (P v)) i j):C i=C j:=by
    induction path with
    | refl => rfl
    | @tail u v previous adjacent ih =>
      by_contra! diff
      have sides:Disjoint (C i) (C v):=Set.disjoint_left.mpr (fun z l r=>diff ((connectedComponentIn_eq l).trans (connectedComponentIn_eq r).symm))
      have incl:C i⊆(P v).pointsᶜ:=fun z hz pp=>Set.disjoint_left.mp sides hz (living v (.tail previous adjacent) pp)
      have first:(P u).p∈C i:=ih.symm ▸ living u previous (by simp [PoleCut.points])
      have last:(P u).q∈C i:=ih.symm ▸ living u previous (by simp [PoleCut.points])
      exact adjacent.2 (isPreconnected_connectedComponentIn.subset_connectedComponentIn first incl last)
  rintro z ⟨j,path,member⟩
  change z∈C i; rw [same path]; exact living j path member

theorem other_component (P:I→PoleCut X) (distinct:∀i j,i≠j → Disjoint (P i).points (P j).points)
    (i a:I) (other:¬Relation.ReflTransGen (fun u v=>(P u).Linked (P v)) i a) :
    componentEnds P i ⊆ connectedComponentIn (P a).pointsᶜ (P i).p :=
  component_on_one_side P i a (fun j reach=>distinct j a (fun e=>other (e ▸ reach))) other

#print axioms other_component
end WellNestedWordProblem.Geometry.RayBoundary
