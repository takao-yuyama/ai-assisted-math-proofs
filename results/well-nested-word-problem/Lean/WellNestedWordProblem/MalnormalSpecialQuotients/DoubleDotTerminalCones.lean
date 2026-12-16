import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotChambers

/-! At the end of the parity filtration each black chamber has a
unique ordinary vertex as its cone point. Each incidence with a
peripheral cube factors through a unique corner of that cube.
These facts use the original peripheral maps, without requiring
them to be injective on the whole vertex set. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot
noncomputable section
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical
variable {L V I:Type} {E:L→L→Prop} {X:Local E V} [Finite L] [Finite V]
local instance instDecidableEqHyperplane_wNMSQTDoubleDotTerminalCones : DecidableEq (Hyperplane X):=Classical.decEq _
local instance instFintypeHyperplane_wNMSQTDoubleDotTerminalCones : Fintype (Hyperplane X):=Fintype.ofFinite _

def Black (t:Mask X) := {C:Cube X // C.Contains t}

namespace Black
variable {t:Mask X}

def anchor (C:Black t) : Sheets X:=C.val.atSheet t C.property

theorem sheet (C:Black t) : (anchor C).2=t:=C.property.choose_spec.2

theorem invariant {A B:Black t} (face:Cube.Face A.val B.val) : anchor A=anchor B:=by
  obtain ⟨_,eq⟩:=face.atSheet A.property
  exact eq

def point (p:Sheets X) (eq:p.2=t) : Black t:=⟨Cube.vertex p,∅,Finset.empty_subset _,by rw [Cube.vertex_corner,eq]⟩

theorem stable (p:Sheets X) (eq:p.2=t) : anchor (point p eq)=p:=by
  exact ((point p eq).val.atSheet_eq _ ∅ (by change ((Cube.vertex p).corner ∅).2=t; rw [Cube.vertex_corner,eq])).trans (Cube.vertex_corner _)

theorem cone (C:Black t) : Cube.Face (point (anchor C) (sheet C)).val C.val :=
  Cube.vertex_face C.val C.property.choose_spec.1

/-- The connected components of this terminal black chamber are
exactly the fibers of the anchor, and each fiber has an initial face. -/
theorem components (A B:Black t) :
    Relation.EqvGen (fun U W:Black t=>Cube.Face U.val W.val) A B ↔ anchor A=anchor B := by
  constructor
  · intro e
    induction e with
    | rel _ _ h=>exact invariant h
    | refl=>rfl
    | symm _ _ _ h=>exact h.symm
    | trans _ _ _ _ _ h k=>exact h.trans k
  · intro eq
    have c:point (anchor A) (sheet A)=point (anchor B) (sheet B):=by apply Subtype.ext; exact congrArg Cube.vertex eq
    have a:=Relation.EqvGen.rel (r:=fun U W:Black t=>Cube.Face U.val W.val) _ _ (cone A)
    have b:=Relation.EqvGen.rel (r:=fun U W:Black t=>Cube.Face U.val W.val) _ _ (cone B)
    rw [←c] at b
    exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ a) b

end Black
namespace RedCube
variable {P:Peripheral X} {t:Mask X}

theorem mixed_corner {C:Black t} {B:RedCube P} (face:Cube.Face C.val B.base) :
    ∃!p:P.W×Mask X,
      (P.vertex p.1,p.2)=Black.anchor C ∧ Face (vertex p) B := by
  obtain ⟨s,hs,eq⟩:=face.corners C.property.choose_spec.1
  let p:=B.corner s
  have bottom:(P.vertex p.1,p.2)=B.base.corner s:=Prod.ext (B.projects s) rfl
  have proj:(P.vertex p.1,p.2)=Black.anchor C:=bottom.trans eq.symm
  refine ⟨p,⟨proj,vertex_face B hs⟩,?_⟩
  intro q hq
  obtain ⟨b,_,_,_,at_cut⟩:=hq.2
  have lift:q=B.corner b:=by simpa using at_cut ∅ (Finset.empty_subset _)
  have qsheet:q.2=(Black.anchor C).2:=congrArg Prod.snd hq.1
  have same_sheet:(B.base.corner b).2=(B.base.corner s).2:=(congrArg (fun v:P.W×Mask X=>v.2) lift.symm).trans
    (qsheet.trans (congrArg Prod.snd eq))
  exact lift.trans (congrArg B.corner (B.base.sheet_injective same_sheet))

end RedCube
theorem terminal_black (Z:I→Peripheral X) (t:Mask X) (C:Cube X) :
    Cell.allowed Z Finset.univ t (.inl C) ↔ C.Contains t := by
  constructor
  · rintro ⟨s,hs,h⟩
    exact ⟨s,hs,funext (fun i=>h i (Finset.mem_univ _))⟩
  · rintro ⟨s,hs,e⟩
    exact ⟨s,hs,fun i _=>congrFun e i⟩

#print axioms Black.components
#print axioms RedCube.mixed_corner
end
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot

