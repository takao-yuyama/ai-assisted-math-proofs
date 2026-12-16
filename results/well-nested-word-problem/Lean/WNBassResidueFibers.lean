import WNBassPortPairing
import WNSurfaceGraphResiduePorts
namespace WellNestedWordProblem.BassSerre.CyclicVertex.Residues
open MullerSchupp.GroupTree WNPlane.FreeFactors
attribute [local instance] WNPlane.projectInstance
variable {G V:Type} [Group G] {t:Rooted V} {a:Action G V t} (d:Domain a)
variable (side:Orbit a→Bool) (alt:∀o (i:Ports d o),side (far d o i) = !(side o))
abbrev Circles:={o:Orbit a // side o=false}
def atCircle (p:CircleEnd d side):Circles side:=⟨p.val.1,p.property⟩
noncomputable def circleOf (p:OldEnd d side):Circles side:=atCircle d side (crossing d side alt p)
def overCircle (c:Circles side) (i:Ports d c.val):CircleEnd d side:=⟨⟨c.val,i⟩,c.property⟩
variable (n:(c:Circles side)→Ports d c.val→ℕ)
def portNumber (j:CircleEnd d side):ℕ:=n (atCircle d side j) j.val.2
noncomputable def order (p:OldEnd d side):ℕ:=portNumber d side n (crossing d side alt p)
variable (c:Circles side)
noncomputable def toLocal (s:(i:Ports d c.val)×Fin (n c i)) :
    WellNestedWordProblem.SurfaceGraph.Seam.Ports (WellNestedWordProblem.SurfaceGraph.Seam.whereAt (circleOf d side alt) (order d side alt n)) c:=by
  let y:=overCircle d side c s.1
  let x:=(crossing d side alt).symm y
  have e:crossing d side alt x=y:=(crossing d side alt).apply_symm_apply y
  have deg:order d side alt n x=n c s.1:=congrArg (portNumber d side n) e
  exact ⟨⟨x,Fin.cast deg.symm s.2⟩,congrArg (atCircle d side) e⟩

theorem local_inj:Function.Injective (toLocal d side alt n c):=by
  rintro ⟨i,k⟩ ⟨j,l⟩ eq
  have ports:=congrArg (fun w=> (crossing d side alt w.val.1).val) eq
  change ((crossing d side alt) ((crossing d side alt).symm (overCircle d side c i))).val =
    ((crossing d side alt) ((crossing d side alt).symm (overCircle d side c j))).val at ports
  simp only [Equiv.apply_symm_apply] at ports
  have ident:i=j:=eq_of_heq (Sigma.mk.inj ports).2
  subst j
  have loc:k.val=l.val:=congrArg (fun w=>w.val.2.val) eq
  exact congrArg (Sigma.mk i) (Fin.ext loc)

theorem depth_of_two [Finite (OldEnd d side)] (two:Nontrivial ((i:Ports d c.val)×Fin (n c i))) :
    2≤WellNestedWordProblem.SurfaceGraph.Seam.depth (WellNestedWordProblem.SurfaceGraph.Seam.whereAt (circleOf d side alt) (order d side alt n)) c:=by
  let _:=two
  let f:=toLocal d side alt n c
  let _:=Fintype.ofFinite (WellNestedWordProblem.SurfaceGraph.Seam.Ports (WellNestedWordProblem.SurfaceGraph.Seam.whereAt (circleOf d side alt) (order d side alt n)) c)
  obtain ⟨x,y,ne⟩:=exists_pair_ne ((i:Ports d c.val)×Fin (n c i))
  let _ : Nontrivial (WellNestedWordProblem.SurfaceGraph.Seam.Ports (WellNestedWordProblem.SurfaceGraph.Seam.whereAt (circleOf d side alt) (order d side alt n)) c):=
    ⟨f x,f y,(local_inj d side alt n c).ne ne⟩
  rw [WellNestedWordProblem.SurfaceGraph.Seam.depth,Nat.card_eq_fintype_card]
  have hb:=Fintype.one_lt_card_iff_nontrivial.mpr (inferInstance:Nontrivial (WellNestedWordProblem.SurfaceGraph.Seam.Ports (WellNestedWordProblem.SurfaceGraph.Seam.whereAt (circleOf d side alt) (order d side alt n)) c))
  omega

#print axioms depth_of_two
end WellNestedWordProblem.BassSerre.CyclicVertex.Residues
