import WNBassAtlasDegrees
namespace WellNestedWordProblem.BassSerre.CyclicVertex.CylinderAtlas
open MullerSchupp.GroupTree WNPlane.FreeFactors WellNestedWordProblem.SurfaceGraph
attribute [local instance] WNPlane.projectInstance
variable {G:Type} [Group G] (A:CylinderAtlas G)
abbrev Inc:= (l:A.Old)×Ports A.d l.val
def flatten : A.Inc≃OldEnd A.d A.side where
  toFun p:=⟨⟨p.1.val,p.2⟩,p.1.property⟩
  invFun p:=⟨⟨p.val.1,p.property⟩,p.val.2⟩
  left_inv _:=rfl
  right_inv _:=rfl
noncomputable def circle (p:A.Inc):=A.target p.1 p.2
noncomputable def indexAt (p:A.Inc):=A.weight p.1 p.2
theorem projected (p:A.Inc):Residues.circleOf A.d A.side A.alternate (A.flatten p)=A.circle p:=rfl
theorem orderAt (p:A.Inc):Residues.order A.d A.side A.alternate A.index (A.flatten p)=A.indexAt p:=rfl

noncomputable def portsEquiv : Seam.Directions A.indexAt≃Seam.Directions (Residues.order A.d A.side A.alternate A.index) where
  toFun p:=⟨A.flatten p.1,p.2⟩
  invFun p:=⟨A.flatten.symm p.1,p.2⟩
  left_inv _:=rfl
  right_inv _:=rfl
noncomputable def overCenter (c:Residues.Circles A.side):
    Seam.Ports (Seam.whereAt A.circle A.indexAt) c≃Seam.Ports
      (Seam.whereAt (Residues.circleOf A.d A.side A.alternate) (Residues.order A.d A.side A.alternate A.index)) c where
  toFun p:=⟨A.portsEquiv p.val,p.property⟩
  invFun p:=⟨A.portsEquiv.symm p.val,p.property⟩
  left_inv _:=rfl
  right_inv _:=rfl
theorem two_at (c:Residues.Circles A.side):2≤Seam.depth (Seam.whereAt A.circle A.indexAt) c:=by
  rw [Seam.depth,Nat.card_congr (A.overCenter c)]; exact A.depth c
#print axioms two_at
end WellNestedWordProblem.BassSerre.CyclicVertex.CylinderAtlas
