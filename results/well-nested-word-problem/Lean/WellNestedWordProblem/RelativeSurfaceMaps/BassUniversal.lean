import WellNestedWordProblem.RelativeSurfaceMaps.DomainSpanning

namespace WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies
open MullerSchupp.GroupTree WNPlane WellNestedWordProblem.BassSerre
attribute [local instance] WNPlane.projectInstance
variable {G V Z:Type} [Group G] [Group Z] {t:Rooted V} {a:Action G V t} (d:Domain a)
variable (f:LabelFamily (Z:=Z) d) (s:EdgeClass a→Z) (no:NoInversion a) (ok:Agreement f s)

theorem agreed_rep (q:EdgeClass a):(agreedLabels f s no ok).edge (representative d q)=s q:=by
  change readEdge f s _=_
  have unit:a.onEdge (1:G) (representative d q)=representative d q:=edge_one a _
  simpa [points,unit,forwardValue] using moved_value f s no ok q 1 true

theorem physical_rep (e:Edge t) (l:home d e.src=e.src) (r:home d e.dst=e.dst):
    let b:=representative d (orbitEdge a e); b=e ∨ b=e.rev:=by
  let q:=orbitEdge a e
  let b:=representative d q
  obtain ⟨ls,rs⟩:=in_domain d (q:=q) ⟨e,rfl,l,r⟩
  have back {u v:V} (hu:home d u=u) (hv:home d v=v) (eq:orbitOf a u=orbitOf a v):u=v:=
    hu.symm.trans ((congrArg d.point eq).trans hv)
  rcases same_orbit_ends (a:=a) b e (represents d q) with ⟨x,y⟩|⟨x,y⟩
  · exact Or.inl (Edge.ext (back ls l x) (back rs r y))
  · exact Or.inr (Edge.ext (back ls r x) (back rs l y))

variable (quiet:∀q,Internal d q→s q=1)
include quiet in
theorem agreed_flat (e:Edge t) (l:home d e.src=e.src) (r:home d e.dst=e.dst):
    (agreedLabels f s no ok).edge e=1:=by
  let L:=agreedLabels f s no ok
  have val: L.edge (representative d (orbitEdge a e))=1:=(agreed_rep d f s no ok _).trans (quiet _ ⟨e,rfl,l,r⟩)
  rcases physical_rep d e l r with dir|rev
  · rwa [dir] at val
  · rw [rev,L.rev] at val
    exact inv_eq_one.mp val

include quiet in
theorem agreed_domain (q:Orbit a):pot (agreedLabels f s no ok) (d.point q)=1:=by
  by_cases root:q=orbitOf a t.root
  · rw [root,d.start];exact potential_root _
  obtain ⟨p,low,adj⟩:=d.link q root
  let e:Edge t:=⟨d.point p,d.point q,adj⟩
  have path:=pot_edge (agreedLabels f s no ok) e
  change pot _ (d.point q)=pot _ (d.point p)*_ at path
  rw [agreed_domain p,agreed_flat d f s no ok quiet e (home_point d p) (home_point d q),one_mul] at path
  exact path
termination_by d.level q

include quiet in
theorem agreed_coordinates (v:V):develop (agreedLabels f s no ok) (coord d v)=pot (agreedLabels f s no ok) v:=by
  rw [computes _ _ (home d v)]
  have trivial:defect d (coord d v) (home d v)=1:=by simp [defect,locates,coord_home]
  rw [locates,BassSerre.twist,trivial,local_one,show pot (agreedLabels f s no ok) (home d v)=1 from agreed_domain d f s no ok quiet _]
  simp

include no ok quiet in
/-- Homomorphisms out of the group acting on the tree are uniquely
specified by the compatible vertex maps and edge transports. -/
theorem realizes_agreement:
    ∃!φ:G→*Z,(∀q (x:FreeFactors.Fix a (d.point q)),φ (x:G)=f q x) ∧ ∀q,φ (generator d q)=s q:=by
  let L:=agreedLabels f s no ok
  let φ:=develop L
  have vertex (q:Orbit a) (x:FreeFactors.Fix a (d.point q)):φ (x:G)=f q x:=by
    simpa only [agreed_domain d f s no ok quiet,one_mul,inv_one,mul_one] using develops_stabilizer f s no ok q x
  have edge (q:EdgeClass a):φ (generator d q)=s q:=by
    change develop L ((coord d (representative d q).src)⁻¹ * coord d (representative d q).dst)=_
    rw [map_mul,map_inv,agreed_coordinates d f s no ok quiet,agreed_coordinates d f s no ok quiet,pot_edge L (representative d q),agreed_rep d f s no ok]
    exact inv_mul_cancel_left _ _
  refine ⟨φ,⟨vertex,edge⟩,fun ψ valid=>?_⟩
  exact ext_maps d ψ φ (fun q x=>(valid.1 q x).trans (vertex q x).symm) (fun q _=>(valid.2 q).trans (edge q).symm)

#print axioms realizes_agreement
end WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies
