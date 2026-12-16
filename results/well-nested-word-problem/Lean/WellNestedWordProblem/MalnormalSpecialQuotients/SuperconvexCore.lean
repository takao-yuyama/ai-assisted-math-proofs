import WellNestedWordProblem.MalnormalSpecialQuotients.SuperconvexHull
import WellNestedWordProblem.MalnormalSpecialQuotients.SuperconvexNeighborhood
import WellNestedWordProblem.MalnormalSpecialQuotients.CubicalMarkedArc

/-! The hull of a fixed thickened orbit is both cocompact and
superconvex in the combinatorial metric of its actual connected
component of the wall dual. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.Hull
open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Walls WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex
attribute [local instance] Electric.Combing.toGroup
variable {G:Type} [GroupLaw G] {seeds:List (Set G)}
abbrev Region (o:V seeds):={v:V seeds//(dualGraph seeds).Reachable o v}

noncomputable def regionDistance (o:V seeds):Distance (Region o) where
  d a b:=(dualGraph seeds).dist a.val b.val
  refl _:=SimpleGraph.dist_self
  symm _ _:=SimpleGraph.dist_comm
  triangle a b c:=(a.property.symm.trans b.property).dist_triangle_left c.val

theorem region_geodesic (o:V seeds):Geodesic (regionDistance o):=by
  intro a b
  let X:=dualGraph seeds
  have ab:X.Reachable a.val b.val:=a.property.symm.trans b.property
  have bt:Between a.val a.val b.val:=⟨.refl _,ab,by simp⟩
  obtain ⟨v,n,_,v0,vn,_,_,reach,iso⟩:=marked_arc bt
  let A:Arc (regionDistance o):=⟨n,fun i=>⟨v i,a.property.trans (reach i)⟩,iso⟩
  refine ⟨A,Subtype.ext v0,Subtype.ext vn,?_⟩
  have eq:=iso 0 n (Nat.zero_le _) (le_refl _)
  simpa [v0,vn,regionDistance,A] using eq.symm

def orbitRegion (H:Subgroup G) (o:V seeds):Set (Region o):={v|v.val∈orbit H o}
def hullRegion (H:Subgroup G) (o:V seeds) (R:Nat):Set (Region o):={v|contains (chunk H o R) v.val}

theorem region_qc (H:Subgroup G) (o:V seeds) (D:Nat) (conv:IntervalClose (orbit H o) D):
    SetConvex (regionDistance o) (orbitRegion H o) D:=by
  intro a h0 h1 i hi
  let x:=a.first.val
  let u:=(a.v i).val
  let y:=a.last.val
  have bt:Between x u y:=by
    refine ⟨a.first.property.symm.trans (a.v i).property,(a.v i).property.symm.trans a.last.property,?_⟩
    change (regionDistance o).d a.first (a.v i)+(regionDistance o).d (a.v i) a.last=(regionDistance o).d a.first a.last
    rw [a.from_first _ hi,a.to_last _ hi,a.endpoints]; omega
  obtain ⟨z,hz,rz,dist⟩:=conv x h0 y h1 u bt
  exact ⟨⟨z,(a.v i).property.trans rz⟩,hz,dist⟩

theorem superconvex_core (H:Subgroup G) (o:V seeds) (C D:Nat) (hyp:Rips.FourPoint (regionDistance o) C)
    (conv:IntervalClose (orbit H o) D) (conn:∀h:H,(dualGraph seeds).Reachable o (translateChoice h.val o))
    (proper:∀r,(ball o r).Finite):
    let R:=D+4*C
    Superconvex.ContainsLines (regionDistance o) (hullRegion H o R) ∧
      ∃F:Finset (V seeds),∀v∈hullRegion H o R,∃h:H,∃u∈F,translateChoice h.val u=v.val:=by
  intro R
  refine ⟨?_,?_⟩
  · apply Superconvex.bounded_hull_contains_lines (region_geodesic o) C D hyp (orbitRegion H o) _ (region_qc H o D conv)
    · rintro v ⟨s,hs,d⟩ U vu
      have in_:v.val∈chunk H o R:=⟨s.val,hs,s.property.symm.trans v.property,by simpa [regionDistance,SimpleGraph.dist_comm] using d⟩
      exact ⟨v.val,in_,vu⟩
    · obtain ⟨b,lo⟩:=bounded_thick_hull H o R D conv conn proper
      refine ⟨b,?_⟩
      intro v hv
      obtain ⟨s,hs,near⟩:=lo v.val v.property hv
      exact ⟨⟨s,v.property.trans near.1.symm⟩,hs,(SimpleGraph.dist_comm (u:=v.val) (v:=s)).le.trans near.2⟩
  · obtain ⟨F,reps⟩:=thick_hull_orbits H o R D conv conn proper
    exact ⟨F,fun v h=>reps v.val v.property h⟩

#print axioms superconvex_core
end WellNestedWordProblem.MalnormalSpecialQuotients.Hull

