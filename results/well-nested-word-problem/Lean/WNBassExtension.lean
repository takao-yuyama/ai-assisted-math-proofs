import WNBassTransport

namespace WellNestedWordProblem.BassSerre
open MullerSchupp.GroupTree
open WNPlane.FreeFactors (Fix)
attribute [local instance] WNPlane.projectInstance
variable {G Z V:Type} [Group G] [Group Z] {t:Rooted V} {a:Action G V t} {d:Domain a}
variable (no:NoInversion a) (free:EdgeFree a) (f:LabelFamily (Z:=Z) d) (s:EdgeClass a→Z) (hs:∀q,Internal d q→s q=1)

include hs in
theorem pot_domain (q:Orbit a) : pot (labels f s no free) (d.point q)=1 := by
  by_cases h:q=orbitOf a t.root
  · rw [h,d.start]; exact potential_root _
  · obtain ⟨p,lt,adj⟩ := d.link q h
    let e:Edge t := ⟨d.point p,d.point q,adj⟩
    have fromE := pot_edge (labels f s no free) e
    change pot _ (d.point q)=pot _ (d.point p)*_ at fromE
    rw [pot_domain p,flat f s no free hs e (home_point _ _) (home_point _ _),one_mul] at fromE
    exact fromE
termination_by d.level q

include hs in
theorem image_coord (v:V) : develop (labels f s no free) (coord d v)=pot (labels f s no free) v := by
  rw [computes _ _ (home d v)]
  have k : defect d (coord d v) (home d v)=1 := by simp [defect,locates,coord_home]
  rw [locates,twist,k,local_one,show pot (labels f s no free) (home d v)=(1:Z) from pot_domain no free f s hs _]
  simp

include hs in
theorem image_fix (q:Orbit a) (x:Fix a (d.point q)) : develop (labels f s no free) x=f q x := by
  have fixed : a.act x (d.point q)=d.point q := x.property
  have k : defect d x (d.point q)=x := by simp [defect,fixed,coord_point]
  rw [computes _ _ (d.point q),fixed,pot_domain no free f s hs,twist,k,local_point]
  simp

noncomputable def generator (d:Domain a) (q:EdgeClass a) : G :=
  (coord d (representative d q).src)⁻¹*coord d (representative d q).dst

theorem generator_internal {q:EdgeClass a} (h:Internal d q) : generator d q=1 := by
  obtain ⟨l,r⟩ := in_domain d h
  have lef := coord_home d (representative d q).src
  have rig := coord_home d (representative d q).dst
  rw [l] at lef; rw [r] at rig
  simp [generator,lef,rig]

include hs in
theorem image_generator (q:EdgeClass a) : develop (labels f s no free) (generator d q)=s q := by
  rw [generator,map_mul,map_inv,image_coord no free f s hs,image_coord no free f s hs,
    pot_edge _ (representative d q),rep_value]
  exact inv_mul_cancel_left _ _

#print axioms image_fix
#print axioms image_generator
end WellNestedWordProblem.BassSerre
