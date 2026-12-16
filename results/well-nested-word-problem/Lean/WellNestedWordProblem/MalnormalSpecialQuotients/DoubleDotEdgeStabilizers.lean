import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotEdgeArrangement
import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotWallCarrierAction
import WellNestedWordProblem.MalnormalSpecialQuotients.OrbitIntersection

/-! Deck transformations act on the physical black labels. Their
individual stabilizers act cocompactly on the carrier origins. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.Development CategoryTheory WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.MalnormalSpecialQuotients.ArtinHull
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.MalnormalSpecialQuotients.Superconvex
noncomputable section

variable {L V : Type} {E : L → L → Prop} {X : Local E V} [Fintype L] [Finite V]
variable (o : V) {D : Finset (Hyperplane X)} {t : Mask X} (a : Hyperplane X)
variable (sy : ∀ a b,E a b → E b a) (ir : ∀ a,¬E a a)
local instance instDecidableEqHyperplane_wNMSQTDoubleDotEdgeStabilizers : DecidableEq (Hyperplane X) := Classical.decEq _

def edgeLabel (u : WallSite (D := D) (t := t) o a) : EdgeCarrierLabel (D := D) (t := t) o a :=
  ⟨(physicalComponent o u.val,wallPosition o a u),u,rfl⟩

theorem edge_carrier_label (u : WallSite (D := D) (t := t) o a) :
    edgeCarrier o a (edgeLabel o a u) = wallCarrier o u := rfl

private abbrev Labels := EdgeCarrierLabel (D := D) (t := t) o a
private abbrev Based (X : Local E V) (o : V) := End (Foot (X := X) (o,0))

include sy ir in
private theorem wall_carrier_label_deck (g : Based X o) {u v : WallSite (D := D) (t := t) o a}
    (same : edgeLabel o a u = edgeLabel o a v) :
    edgeLabel o a (wallDeck g u) = edgeLabel o a (wallDeck g v) := by
  have data := congrArg Subtype.val same
  have conn := (wall_component_iff_labels sy ir u v).mpr ⟨congrArg Prod.fst data,congrArg Prod.snd data⟩
  obtain ⟨cut_,link_⟩ := (wall_component_iff_labels sy ir _ _).mp (wall_deck_connected g conn)
  exact Subtype.ext (Prod.ext cut_ link_)

private def moveEdgeLabel (g : Based X o) (b : Labels (D := D) (t := t) o a) :=
  edgeLabel o a (wallDeck g b.property.choose)

include sy ir in
private theorem move_edge_label (g : Based X o) (u : WallSite (D := D) (t := t) o a) :
    moveEdgeLabel o a g (edgeLabel o a u) = edgeLabel o a (wallDeck g u) := by
  apply wall_carrier_label_deck o a sy ir
  exact Subtype.ext (edgeLabel o a u).property.choose_spec

/-- The action on black labels induced from the actual lifted
black edge components. -/
@[instance_reducible] def edgeLabelAction : MulAction (Based X o) (Labels (D := D) (t := t) o a) where
  smul := moveEdgeLabel o a
  one_smul b := by
    obtain ⟨_,⟨u,rfl⟩⟩ := b
    change moveEdgeLabel o a 1 (edgeLabel o a u) = edgeLabel o a u
    rw [move_edge_label o a sy ir]
    exact congrArg (edgeLabel o a) (Subtype.ext (Subtype.ext (deck_one _ _)))
  mul_smul g h b := by
    obtain ⟨_,⟨u,rfl⟩⟩ := b
    change moveEdgeLabel o a (g*h) (edgeLabel o a u) =
      moveEdgeLabel o a g (moveEdgeLabel o a h (edgeLabel o a u))
    rw [move_edge_label o a sy ir,move_edge_label o a sy ir,move_edge_label o a sy ir]
    exact congrArg (edgeLabel o a) (Subtype.ext (Subtype.ext (deck_mul _ _ _ _)))

/-- A based deck transformation, read as a loop in the original
finite special model. -/
def ambientDeckHom : Based X o →* loops X o :=
  ((loops (cover X) (o,0)).subtype.codRestrict _ (fun h => DoubleDot.forget X h.property)).comp (labelMap (o,0))

@[instance_reducible] def developedDeckAction : MulAction (Based X o) (sites X o) :=
  letI := Development.deck X o
  MulAction.compHom _ (ambientDeckHom o)

omit [Fintype L] [Finite V] in
theorem developed_deck_coordinate (g : Based X o) (x : sites X o) :
    letI := developedDeckAction (X := X) o
    (g • x).val = word g * x.val := rfl

include sy ir in
theorem edge_carrier_moves (g : Based X o) (b : EdgeCarrierLabel (D := D) (t := t) o a)
    (x : sites X o) (hx : x ∈ edgeCarrier o a b) :
    letI := edgeLabelAction (D := D) (t := t) o a sy ir
    letI := developedDeckAction (X := X) o
    g • x ∈ edgeCarrier o a (g • b) := by
  obtain ⟨_,⟨u,rfl⟩⟩ := b
  change _ ∈ edgeCarrier o a (moveEdgeLabel o a g (edgeLabel o a u))
  rw [move_edge_label o a sy ir]
  exact move_wall_carrier sy ir g u (developed_deck_coordinate o g x) hx

include sy ir in
/-- Choosing one lifted origin per finite face bounds all origins
in a label uniformly close to an orbit of its stabilizer. -/
theorem edge_carrier_near_stabilizer (b : EdgeCarrierLabel (D := D) (t := t) o a) (root : sites X o) :
    letI := edgeLabelAction (D := D) (t := t) o a sy ir
    letI := developedDeckAction (X := X) o
    ∃ r : ℕ, edgeCarrier o a b ⊆ orbitNear (D := metric X o) root (MulAction.stabilizer (Based X o) b) r := by
  classical
  let _ : MulAction (Based X o) (Labels (D := D) (t := t) o a) := edgeLabelAction o a sy ir
  let _ : MulAction (Based X o) (sites X o) := developedDeckAction o
  let F := {C : Cube X // ∃ u : WallSite (D := D) (t := t) o a,
    edgeLabel o a u = b ∧ u.val.val.face = C}
  let _ : Fintype F := Fintype.ofFinite F
  let rep (C : F) := C.property.choose
  let r := Finset.univ.sup (fun C : F => (metric X o).d (physicalSite o (rep C).val) root)
  refine ⟨r,?_⟩
  intro x hx
  have b_label : edgeLabel o a b.property.choose = b := Subtype.ext b.property.choose_spec
  have hx' : x ∈ wallCarrier o b.property.choose := by
    change x ∈ edgeCarrier o a (edgeLabel o a b.property.choose)
    rwa [b_label]
  obtain ⟨v,vx,cut_,link_⟩ := wall_carrier_realized _ x hx'
  have v_label : edgeLabel o a v = b := (Subtype.ext (Prod.ext cut_ link_)).trans b_label
  let C : F := ⟨v.val.val.face,v,v_label,rfl⟩
  have original_face : (rep C).val.val.face = v.val.val.face := C.property.choose_spec.2
  obtain ⟨g, reaches_⟩ := deck_between (Foot (X := X) (o,0)) original_face
  have at_v : wallDeck g (rep C) = v := Subtype.ext (Subtype.ext reaches_)
  have same : edgeLabel o a (rep C) = b := C.property.choose_spec.1
  have fixed : g • b = b := by
    change moveEdgeLabel o a g b = b
    calc
      moveEdgeLabel o a g b = moveEdgeLabel o a g (edgeLabel o a (rep C)) :=
        congrArg (moveEdgeLabel o a g) same.symm
      _ = edgeLabel o a (wallDeck g (rep C)) := move_edge_label o a sy ir g (rep C)
      _ = b := (congrArg (edgeLabel o a) at_v).trans v_label
  have point_eq : g • physicalSite o (rep C).val = x := by
    apply Subtype.ext
    rw [developed_deck_coordinate,←vx]
    change word g*coordinate (rep C).val.val = coordinate v.val.val
    rw [←deck_coordinate,reaches_]
  refine ⟨⟨g,fixed⟩,?_⟩
  change (metric X o).d x (g • root) ≤ r
  rw [←point_eq]
  change dist E (word g*(physicalSite o (rep C).val).val) (word g*root.val) ≤ r
  rw [translate_dist]
  exact Finset.le_sup (f := fun C : F => (metric X o).d (physicalSite o (rep C).val) root)
    (Finset.mem_univ C)

end
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube.edge_carrier_near_stabilizer
