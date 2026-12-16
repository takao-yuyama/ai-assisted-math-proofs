import WNBassAtlasPorts
namespace WellNestedWordProblem.BassSerre.CyclicVertex.CylinderAtlas
open MullerSchupp.GroupTree WellNestedWordProblem.SurfaceGraph
attribute [local instance] WNPlane.projectInstance
variable {G:Type} [Group G] (A:CylinderAtlas G)
abbrev CenterInc:=(c:Residues.Circles A.side)×Ports A.d c.val
noncomputable def centerPorts : A.Inc≃A.CenterInc:=
  (A.flatten.trans (crossing A.d A.side A.alternate)).trans
    {toFun:=fun p=>⟨⟨p.val.1,p.property⟩,p.val.2⟩,invFun:=fun p=>⟨⟨p.1.val,p.2⟩,p.1.property⟩,
     left_inv:=fun _=>rfl,right_inv:=fun _=>rfl}
abbrev LocalDirections:=(c:Residues.Circles A.side) × (i:Ports A.d c.val) × Fin (A.index c i)
noncomputable def centerDirections : Seam.Directions A.indexAt≃A.LocalDirections:=
  let carrier : A.CenterInc → Type := fun p=>Fin (A.index p.1 p.2)
  let a : Seam.Directions A.indexAt≃(p:A.CenterInc)×carrier p :=
    Equiv.sigmaCongr A.centerPorts (fun _=>Equiv.refl _)
  let b : ((p:A.CenterInc)×carrier p)≃A.LocalDirections :=
    {toFun:=fun p=>⟨p.1.1,p.1.2,p.2⟩,invFun:=fun p=>⟨⟨p.1,p.2.1⟩,p.2.2⟩,
     left_inv:=fun _=>rfl,right_inv:=fun _=>rfl}
  a.trans b
abbrev Neighbor:=(c:Residues.Circles A.side)×{v:A.V // A.t.Adj (A.d.point c.val) v}
noncomputable def positions : Seam.Directions A.indexAt≃A.Neighbor:=
  A.centerDirections.trans (Equiv.sigmaCongrRight (fun c=>Equiv.ofBijective _ (A.enumerates c)))
theorem coordinate (p:Seam.Directions A.indexAt):(A.positions p).1=A.circle p.1:=rfl
theorem realized (p:Seam.Directions A.indexAt):
    (A.positions p).2.val=A.a.act ((A.base (A.circle p.1):G)^(p.2.val:ℤ)) (germ A.d (A.circle p.1).val (opposite A.d p.1.1.val p.1.2)).dst:=rfl
theorem different_positions {p q:Seam.Directions A.indexAt} (same:A.circle p.1=A.circle q.1) (ne:p≠q):
    (A.positions p).2.val≠(A.positions q).2.val:=by
  intro coincide
  apply ne
  apply A.positions.injective
  apply Sigma.ext ((A.coordinate p).trans (same.trans (A.coordinate q).symm))
  have id:(A.positions p).1=(A.positions q).1:=(A.coordinate p).trans (same.trans (A.coordinate q).symm)
  generalize A.positions p=P at id coincide ⊢
  generalize A.positions q=Q at id coincide ⊢
  obtain ⟨c,x⟩:=P; obtain ⟨d,y⟩:=Q; cases id
  exact heq_of_eq (Subtype.ext coincide)
#print axioms different_positions
end WellNestedWordProblem.BassSerre.CyclicVertex.CylinderAtlas
