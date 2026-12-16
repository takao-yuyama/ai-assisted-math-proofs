import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotCutAction
import WellNestedWordProblem.MalnormalSpecialQuotients.UniversalPartComponents
import WellNestedWordProblem.MalnormalSpecialQuotients.FiniteFaceGroups

/-! Stabilizers for the splitting tree are the actual images
of the component groups. For a finite face poset every such
image is finitely generated, without requiring injectivity. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover
open CategoryTheory WellNestedWordProblem.MalnormalSpecialQuotients.ChamberGluing
noncomputable section
variable {C:Type} [Preorder C] (P:C→Prop) (o:FreeGroupoid C)
def basedInclusion (a:Slice P o):End (FreeGroupoid.mk (projected P o a))→*End o:=
  (Frames.changeBase a.val.route).comp ((fromPart P).mapEnd _)

def movedAt (g:End o) (a:Slice P o):Slice P o:=⟨deck o g a.val,a.property⟩

theorem fixes_part (g:End o) (a:Slice P o):movePart o P g (inPart P o a)=inPart P o a ↔
    g∈(basedInclusion P o a).range:=by
  change inPart P o (movedAt P o g a)=inPart P o a ↔ _
  rw [component_iff]
  let x:=FreeGroupoid.mk (projected P o a)
  let F:=fromPart P
  let r:o⟶F.obj x:=a.val.route
  change (∃p:End x,(inv g≫r)≫F.map p=r) ↔ _
  constructor
  · rintro ⟨p,e⟩
    refine ⟨p,?_⟩
    have h:=congrArg (fun z:o⟶F.obj x=>g≫z≫inv r) e
    change r≫F.map p≫Groupoid.inv r=g
    simpa [Category.assoc,Groupoid.inv_eq_inv] using h
  · rintro ⟨p,rfl⟩
    refine ⟨p,?_⟩
    change (inv (r≫F.map p≫Groupoid.inv r)≫r)≫F.map p=r
    simp [Groupoid.inv_eq_inv]

theorem image_fg [Finite C] (a:Slice P o):(basedInclusion P o a).range.FG:=by
  letI : Group.FG (End (FreeGroupoid.mk (projected P o a))) :=Frames.finite_presentation_generators _
  exact (Group.fg_iff_subgroup_fg _).mp inferInstance

#print axioms fixes_part
#print axioms image_fg
end
end WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover

