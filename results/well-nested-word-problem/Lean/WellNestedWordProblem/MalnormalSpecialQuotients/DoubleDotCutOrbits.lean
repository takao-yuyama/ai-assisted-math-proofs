import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotCutAction

/-! Finite face data imply finite orbit sets for every chamber,
every piece of a cutting wall and every subdivided incidence
edge of the tree. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover
open CategoryTheory WellNestedWordProblem.MalnormalSpecialQuotients.CutGraph
noncomputable section
variable {C:Type} [Preorder C] [Finite C] (o:FreeGroupoid C)

abbrev baseDomain (P:C→Prop):= {x:C//P x ∧ Nonempty (o⟶FreeGroupoid.mk x)}

def representative (P:C→Prop) (a:baseDomain o P):Components (pull o P):=
  classOf (start (C:=C) (x:=a.val) a.property.2.some) a.property.1

theorem part_orbits (P:C→Prop):∃A:Finset (Components (pull o P)),∀u,∃g:End o,movePart o P g u∈A:=by
  classical
  let A:=(Set.finite_range (representative o P)).toFinset
  refine ⟨A,?_⟩
  intro c
  induction c using Quot.ind with
  | _ x=>
    let b:baseDomain o P:=⟨x.val.face,x.property,⟨x.val.route⟩⟩
    let v:=start (C:=C) (x:=b.val) b.property.2.some
    obtain ⟨g,h⟩:=deck_between o (a:=x.val) (b:=v) rfl
    refine ⟨g,(Set.finite_range _).mem_toFinset.mpr ⟨b,?_⟩⟩
    apply congrArg (Quot.mk _)
    exact Subtype.ext h.symm

variable (P Q:C→Prop)
theorem node_orbits:∃A:Finset (CutNode o P Q),∀u,∃g:End o,move o P Q g u∈A:=by
  classical
  obtain ⟨A,l⟩:=part_orbits o P
  obtain ⟨B,r⟩:=part_orbits o Q
  obtain ⟨D,m⟩:=part_orbits o (fun x=>P x ∧ Q x)
  refine ⟨(A.image Point.left∪B.image Point.right)∪D.image Point.middle,?_⟩
  intro u
  cases u with
  | left x=>
    obtain ⟨g,e⟩:=l x
    exact ⟨g,Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_,e,rfl⟩))⟩
  | right x=>
    obtain ⟨g,e⟩:=r x
    exact ⟨g,Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,e,rfl⟩))⟩
  | middle x=>
    obtain ⟨g,e⟩:=m x
    exact ⟨g,Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,e,rfl⟩)⟩

#print axioms node_orbits
end
end WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover

