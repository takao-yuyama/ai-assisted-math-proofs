import WellNestedWordProblem.FiniteCyclicHierarchy.EdgeBlocks

/-! Two faces belong to the same cone component when they can be joined
through simple cones. For a generating pair, use the two sides of a
spoke and a path in the link that avoids that spoke. -/

namespace WellNestedWordProblem.FiniteCyclicHierarchy.Complex

open SimpleGraph
variable {V : Type} (X : Complex V)

def ordered {x y z : V} (face : X.face x y z) : X.OrderedFace := ⟨(x, y, z), face⟩

def rotateFace (f : X.OrderedFace) : X.OrderedFace := X.ordered (X.rotate f.property)
def swapFace (f : X.OrderedFace) : X.OrderedFace := X.ordered (X.swap f.property)
def swapLastFace (f : X.OrderedFace) : X.OrderedFace := X.rotateFace (X.swapFace f)

def linkAway (x b : V) : SimpleGraph V where
  Adj y z := y ≠ b ∧ z ≠ b ∧ X.face x y z
  symm := ⟨fun {_ _} h => ⟨h.2.1, h.1, X.rotate (X.swap h.2.2)⟩⟩
  loopless := ⟨fun _ h => (X.side (X.rotate h.2.2)).ne rfl⟩

inductive ConeStep : X.OrderedFace → X.OrderedFace → Prop
  | rotate (f : X.OrderedFace) : ConeStep f (X.rotateFace f)
  | swap (f : X.OrderedFace) : ConeStep f (X.swapFace f)
  | fan {x b y z : V} (f : X.face x b y) (g : X.face x b z)
      (path : (X.linkAway x b).Reachable y z) : ConeStep (X.ordered f) (X.ordered g)

def coneSetoid : Setoid X.OrderedFace := Relation.EqvGen.setoid X.ConeStep

abbrev ConeBlock := Quotient X.coneSetoid

def cone (f : X.OrderedFace) : X.ConeBlock := Quotient.mk _ f

theorem cone_rotate (f : X.OrderedFace) : X.cone (X.rotateFace f) = X.cone f :=
  (Quotient.sound (s := X.coneSetoid) (.rel _ _ (.rotate f))).symm

theorem cone_swap (f : X.OrderedFace) : X.cone (X.swapFace f) = X.cone f :=
  (Quotient.sound (s := X.coneSetoid) (.rel _ _ (.swap f))).symm

theorem cone_swapLast (f : X.OrderedFace) : X.cone (X.swapLastFace f) = X.cone f :=
  (X.cone_rotate _).trans (X.cone_swap f)

theorem cone_of_linkAway {x b y z : V} (f : X.face x b y) (g : X.face x b z)
    (reach : (X.linkAway x b).Reachable y z) : X.cone (X.ordered f) = X.cone (X.ordered g) :=
  Quotient.sound (.rel _ _ (.fan f g reach))

abbrev SideEdge := ↥X.graph.edgeSet

def sideEdge {x y : V} (edge : X.graph.Adj x y) : X.SideEdge :=
  ⟨s(x, y), X.graph.mem_edgeSet.mpr edge⟩

theorem sideEdge_symm {x y : V} (edge : X.graph.Adj x y) : X.sideEdge edge.symm = X.sideEdge edge :=
  Subtype.ext Sym2.eq_swap

def OnFace (s : X.SideEdge) (f : X.OrderedFace) : Prop :=
  s.val = s(f.val.1, f.val.2.1) ∨ s.val = s(f.val.2.1, f.val.2.2) ∨ s.val = s(f.val.2.2, f.val.1)

def ConeIncident (c : X.ConeBlock) (e : X.SideEdge) : Prop :=
  ∃ f : X.OrderedFace, X.cone f = c ∧ X.OnFace e f

def coneGraph : SimpleGraph (X.SideEdge ⊕ X.ConeBlock) where
  Adj
  | .inl e, .inr c => X.ConeIncident c e
  | .inr c, .inl e => X.ConeIncident c e
  | _, _ => False
  symm := ⟨by rintro (e|c) (d|b) <;> exact id⟩
  loopless := ⟨by rintro (e|c) <;> exact id⟩

end WellNestedWordProblem.FiniteCyclicHierarchy.Complex
