import WNSurfaceGraphIntermediateGraph
import WNSurfaceGraphDegreeTwo
namespace WellNestedWordProblem.GraphPair.SplitPattern
open WellNestedWordProblem.SurfaceGraph.Ribbon
variable {S E T:Type} (B:SplitPattern S E T) {x:S→ℕ} (g:Gluing B.ordinary.table x)
def germDirection : Darts (B.MiddleEdge x)→Direction E:=Sum.elim (fun e=>(e.1,true)) (fun e=>(e.1,false))
noncomputable def address (d:Darts (B.MiddleEdge x)) := (B.middleSite g d,B.germDirection d)

theorem addresses_unique : Function.Injective (B.address g) := by
  rintro (p|p) (q|q) eq
  · exact congrArg Sum.inl ((B.middle_folded g).outgoing _ _ (congrArg (fun v:Vertices x×Direction E=>v.2.1) eq) (congrArg Prod.fst eq))
  · cases (congrArg (fun v:Vertices x×Direction E=>v.2.2) eq)
  · cases (congrArg (fun v:Vertices x×Direction E=>v.2.2) eq)
  · exact congrArg Sum.inr ((B.middle_folded g).incoming _ _ (congrArg (fun v:Vertices x×Direction E=>v.2.1) eq) (congrArg Prod.fst eq))

theorem corner_address (q:B.Corner x) (b:Bool) :
    B.address g ((B.middleDiagram g).dart q b)=(q.2.val,turnGerm B.next B.dir (q.1,b)) :=
  Prod.ext (B.middle_corner g _ _) (B.middle_label g _ _)

abbrev IncFlags (v:Vertices x) (d:Direction E) := {f:Active (B.core v.1).val.1 // turnGerm B.next B.dir f.val=d}

noncomputable def flagsAt (d:Darts (B.MiddleEdge x)) :
    GermFiber (fun q:B.Corner x×Bool=>(B.middleDiagram g).dart q.1 q.2) d ≃
      B.IncFlags (B.middleSite g d) (B.germDirection d) where
  toFun := by
    rintro ⟨⟨⟨i,u⟩,b⟩,eq⟩
    have h:= (B.corner_address g ⟨i,u⟩ b).symm.trans (congrArg (B.address g) eq)
    have id:u.val=B.middleSite g d:=congrArg Prod.fst h
    exact ⟨⟨(i,b),id ▸ u.property⟩,congrArg Prod.snd h⟩
  invFun := by
    rintro ⟨⟨⟨i,b⟩,hi⟩,eq⟩
    let q:B.Corner x:=⟨i,⟨B.middleSite g d,hi⟩⟩
    exact ⟨(q,b),B.addresses_unique g ((B.corner_address g q b).trans (Prod.ext rfl eq))⟩
  left_inv := by
    rintro ⟨⟨⟨i,u⟩,b⟩,eq⟩
    have id:u.val=B.middleSite g d:=((B.middle_corner g ⟨i,u⟩ b).symm.trans (congrArg (B.middleSite g) eq))
    apply Subtype.ext
    change ((⟨i,⟨B.middleSite g d,id ▸ u.property⟩⟩:B.Corner x),b)=(⟨i,u⟩,b)
    exact Prod.ext (congrArg (Sigma.mk i) (Subtype.ext id.symm)) rfl
  right_inv := by rintro ⟨⟨⟨i,b⟩,hi⟩,eq⟩; rfl

def MiddleTwoRegular := ∀d:Darts (B.MiddleEdge x),Nat.card (B.IncFlags (B.middleSite g d) (B.germDirection d))=2

noncomputable def middleOrientation [Finite (B.Corner x)] [Finite (B.MiddleEdge x)] (valence:B.MiddleTwoRegular g) :
    OrientedLinks (B.middleDiagram g) :=
  degreeTwo _ (fun d=>(Nat.card_congr (B.flagsAt g d)).trans (valence d))

#print axioms middleOrientation
end WellNestedWordProblem.GraphPair.SplitPattern
