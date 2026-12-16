import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotStabilizers

/-! The designated peripheral component groups are elliptic for the
actual splitting tree. A lifted red component belongs to the
intersection side and hence fixes a middle vertex. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover
open CategoryTheory
noncomputable section
variable {C:Type} [Preorder C] (o:FreeGroupoid C) {A P Q:C→Prop}

theorem fixed_larger (ab:∀x,A x→P x) (v:Slice A o) (g:End o)
    (fix:movePart o A g (inPart A o v)=inPart A o v):
    let w:Slice P o:=⟨v.val,ab _ v.property⟩
    movePart o P g (inPart P o w)=inPart P o w:=by
  let f:=castComponent (P:=pull o A) (Q:=pull o P) (fun x h=>ab x.face h)
  exact congrArg f fix

theorem peripheral_fixed (red:∀x,A x→P x ∧ Q x) (v:Slice A o):
    ∃u:CutNode o P Q,∀g∈(basedInclusion A o v).range,move o P Q g u=u:=by
  let R (x:C):=P x ∧ Q x
  let w:Slice R o:=⟨v.val,red _ v.property⟩
  refine ⟨.middle (inPart R o w),?_⟩
  intro g hg
  exact congrArg CutGraph.Point.middle (fixed_larger o red v g ((fixes_part A o g v).mpr hg))
end
end WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover

namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical CategoryTheory WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover
noncomputable section
variable {L V I:Type} {E:L→L→Prop} {X:Local E V} (Z:I→Peripheral X)
variable {D:Finset (Hyperplane X)} {t:Mask X}
local instance instDecidableEqHyperplane_wNMSQTDoubleDotPeripheralElliptic : DecidableEq (Hyperplane X):=Classical.decEq _

def peripheralSide (i:I) (c:Stage Z D t):Prop:=∃a:RedCube (Z i),c.val=.inr ⟨i,a⟩

theorem peripheral_elliptic (o:FreeGroupoid (Stage Z D t)) (a:Hyperplane X) (i:I)
    (v:Slice (peripheralSide Z i) o):
    ∃u:CutNode o (side Z a 0) (side Z a 1),
      ∀g∈(basedInclusion (peripheralSide Z i) o v).range,move o (side Z a 0) (side Z a 1) g u=u:=by
  apply peripheral_fixed
  rintro c ⟨b,e⟩
  change Cell.allowed Z _ _ c.val ∧ Cell.allowed Z _ _ c.val
  rw [e]
  exact ⟨trivial,trivial⟩

#print axioms peripheral_elliptic
end
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

