import WNGraphPairVertexMaximum
import WNGraphPairAffineWitnesses

namespace WellNestedWordProblem.GraphPair.RelativeVertex
open WellNestedWordProblem.SurfaceGraph.Presentation WellNestedWordProblem.GraphPair.Whitehead WellNestedWordProblem.GraphPair.RelativeTree WellNestedWordProblem.Geometry.RayBoundary
attribute [local instance] WNPlane.projectInstance
variable {V E X T:Type} {A:V→Type} [∀v,Group (A v)] (D:Graph A E) (o:V)
variable [DecidableEq X] (u:A o≃*FreeGroup X)

include u in
theorem long_image (faith:Function.Injective (inclusion D o)) (x:A o) (live:inclusion D o x≠1) :
    ¬IsOfFinOrder (inclusion D o x) := by
  intro tor
  obtain ⟨n,pos,h⟩:=tor.exists_pow_eq_one
  have non:u x≠1:=fun eq=>live (by rw [show x=1 from u.injective (eq.trans u.map_one.symm),map_one])
  have trivial:x^n=1:=faith (by rw [map_pow,h,map_one])
  have length:=power_length non n
  rw [←map_pow,trivial,map_one] at length
  simp [FreeGroup.norm] at length
  omega

theorem one_ended_irreducible (faith:Function.Injective (inclusion D o)) {ev:T→PiOne D}
    (m:MullerSchupp.CenterGeometry.Marking ev) (one:OneEnded ev) : ¬HasFreeSplitting (words D o u) := by
  classical
  intro splits
  obtain ⟨L,R,gl,gr,nl,nr,e,left,right⟩:=(equivalence D o u).mp splits
  obtain ⟨s,k,proj,unit,first,second⟩:=global_section D o e left right
  obtain ⟨a,b,ha,hb⟩:=nontrivial_images D o e faith
  exact separated_conjugate s proj k unit m one (long_image D o u faith _ ha) hb (first a) (second b)

theorem one_ended_maximum [Finite E] [Fintype X] [Nontrivial X] (faith:Function.Injective (inclusion D o))
    {ev:T→PiOne D} (m:MullerSchupp.CenterGeometry.Marking ev) (one:OneEnded ev) :
    ∃v:Multiword (Incidences D o) X,Represents (words D o u) v ∧ Nonempty (Maximum v) := by
  let _ : Fintype (Incidences D o):=Fintype.ofFinite _
  exact admissible_maximum _ (one_ended_irreducible D o u faith m one)

#print axioms one_ended_maximum
end WellNestedWordProblem.GraphPair.RelativeVertex
