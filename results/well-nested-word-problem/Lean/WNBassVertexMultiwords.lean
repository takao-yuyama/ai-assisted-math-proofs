import WNBassAffineSections
import WNBassGeometricPorts
import WNGraphPairOneEndedMaximum
namespace WellNestedWordProblem.BassSerre.CyclicVertex
open MullerSchupp.GroupTree MullerSchupp.GroupTreeSubdivision WNPlane.FreeFactors WellNestedWordProblem.GraphPair.RelativeTree WellNestedWordProblem.GraphPair.RelativeVertex WellNestedWordProblem.GraphPair.Whitehead
open WellNestedWordProblem.Geometry.RayBoundary WellNestedWordProblem.Geometry.CyclicStabilizers Monoid
attribute [local instance] WNPlane.projectInstance
variable {G V X T:Type} [Group G] {t:Rooted V} {a:Action G V t} (d:Domain a) (o:Orbit a)
abbrev Ports:= {q:EdgeClass a // orbitOf a (representative d q).src=o} ⊕ {q:EdgeClass a // orbitOf a (representative d q).dst=o}
variable (z:∀q,Rim (a:=a) (representative d q))
noncomputable def valueAtPort : Ports d o→Fix a (d.point o)
  | .inl ⟨q,h⟩=>h ▸ leftRim d _ (z q)
  | .inr ⟨q,h⟩=>h ▸ rightRim d _ (z q)
variable [DecidableEq X] (u:Fix a (d.point o)≃*FreeGroup X)
noncomputable def multiword : Multiword (Ports d o) X:=fun i=>(u (valueAtPort d o z i)).toWord
theorem reads (i:Ports d o) : eval (multiword d o z u i)=u (valueAtPort d o z i) := by
  rw [←mk_eval,multiword,FreeGroup.mk_toWord]

theorem nonsplit (no:NoInversion a) (span:∀q (v:Rim (a:=a) (representative d q)),∃n:ℤ,z q^n=v)
    {ev:T→G} (m:MullerSchupp.CenterGeometry.Marking ev) (one:OneEnded ev) : ¬HasFreeSplitting (multiword d o z u) := by
  classical
  rintro ⟨L,R,gl,gr,nl,nr,split,all⟩
  let e:=u.trans split
  have left (q) (h:orbitOf a (representative d q).src=o):Ell d o e (h ▸ leftRim d _ (z q)):=by
    simpa only [reads,valueAtPort,Ell,e,MulEquiv.trans_apply] using all (.inl ⟨q,h⟩)
  have right (q) (h:orbitOf a (representative d q).dst=o):Ell d o e (h ▸ rightRim d _ (z q)):=by
    simpa only [reads,valueAtPort,Ell,e,MulEquiv.trans_apply] using all (.inr ⟨q,h⟩)
  obtain ⟨s,k,proj,unit,first,second⟩:=section_lifts d o e z span no left right
  obtain ⟨x,hx⟩:=exists_ne (1:L)
  obtain ⟨y,hy⟩:=exists_ne (1:R)
  have injL:Function.Injective (atA e):=e.symm.injective.comp Coprod.inl_injective
  have injR:Function.Injective (atB e):=e.symm.injective.comp Coprod.inr_injective
  have live:u (atA e x)≠1:=fun h=>hx (injL ((u.injective (h.trans u.map_one.symm)).trans (atA e).map_one.symm))
  have non:(atB e y:G)≠1:=fun h=>hy (injR ((Subtype.ext h).trans (atB e).map_one.symm))
  have inf:¬IsOfFinOrder (atA e x:G):=by
    intro tor
    obtain ⟨n,pos,pw⟩:=tor.exists_pow_eq_one
    have bound:=power_length live n
    have local_power:atA e x^n=1:=Subtype.ext pw
    rw [←map_pow,local_power,map_one] at bound; simp [FreeGroup.norm] at bound; omega
  exact separated_conjugate s proj k unit m one inf non (first x) (second y)

theorem maximum_at [Fintype X] [Nontrivial X] (no:NoInversion a) (fin:FiniteEdgeOrbits a)
    (cyclic:CyclicEdges a)
    {ev:T→G} (m:MullerSchupp.CenterGeometry.Marking ev) (one:OneEnded ev) :
    ∃z:∀q,Rim (a:=a) (representative d q),(∀q (v:Rim (a:=a) (representative d q)),∃n:ℤ,z q^n=v) ∧
      ∃v:Multiword (Ports d o) X,Represents (multiword d o z u) v ∧ Nonempty (Maximum v) := by
  let _ : Finite (EdgeClass a):=finite_edge_classes fin
  let _ : Fintype (Ports d o):=Fintype.ofFinite _
  obtain ⟨g,pow⟩:=rim_generators d cyclic
  exact ⟨g,pow,admissible_maximum _ (nonsplit d o g u no pow m one)⟩

#print axioms maximum_at
end WellNestedWordProblem.BassSerre.CyclicVertex
