import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotRedWallEdges
import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotEdgeStabilizers
import WellNestedWordProblem.MalnormalSpecialQuotients.SelectedCarrierForest

/-! The edges used for the actual attachment forest are detected by
both endpoints of a transverse edge in one peripheral elevation.
Their graph is contained in the geometric intersection forest. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.CubicalGeometry.Depth WellNestedWordProblem.MalnormalSpecialQuotients.Superconvex WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {G L V I : Type} [GroupLaw G] [Fintype L] [Finite V]
variable {E : L → L → Prop} {X : Local E V} (o : V)
variable {D : Finset (Hyperplane X)} {t : Mask X} (a : Hyperplane X)

variable (e : G ≃* loops X o) (P : I → Subgroup G) (Z : I → Peripheral X) (p : PeripheralFrame X o Z)

/-- A peripheral elevation meets the full transverse edge. -/
def transverseContact (b : EdgeCarrierLabel (D := D) (t := t) o a) (c : Coset P) : Prop :=
  ∃ x ∈ edgeCarrier o a b, ∃ y : sites X o,
    y.val = x.val * gen E (color X a) ∧
    x ∈ peripheralSupport X o e P Z p c ∧ y ∈ peripheralSupport X o e P Z p c

def transverseGraph :=
  intersectionGraph (transverseContact (D := D) (t := t) o a e P Z p)

/-- A transverse attachment in particular gives a common origin. -/
theorem transverse_graph_le (C M : ℕ)
    (spread : ArtinWall.WallOriginsSeparate X o (2*allowance C 0 M+3*C))
    (chambers : ∀ (k j : CutLocal.live X o (D : Set (Hyperplane X)) t), k ≠ j →
      ∀ x ∈ CutLocal.block X o (D : Set (Hyperplane X)) k.val,
        ∀ y ∈ CutLocal.block X o (D : Set (Hyperplane X)) j.val,
          2*allowance C 0 M+3*C < dist E x.val y.val)
    (overlap : ∀ r s : Coset P, r ≠ s → OverlapBound (metric X o)
      (peripheralSupport X o e P Z p r) (peripheralSupport X o e P Z p s) (4*C) M) :
    transverseGraph (D := D) (t := t) o a e P Z p ≤
      carrierGraph (edgeArrangement o a e P Z p C M spread chambers overlap) := by
  rintro (b|c) (b'|c') h
  · exact h
  · obtain ⟨x,black,_,_,red,_⟩ := h
    exact ⟨x,black,red⟩
  · obtain ⟨x,black,_,_,red,_⟩ := h
    exact ⟨x,black,red⟩
  · exact h

theorem line_supplies_contact (b : EdgeCarrierLabel (D := D) (t := t) o a) (c : Coset P)
    (super_ : ContainsLines (metric X o) (peripheralSupport X o e P Z p c))
    (line_ : ∃ l : Line (metric X o), ∀ i, l.atIndex i ∈ edgeCarrier o a b ∩ peripheralSupport X o e P Z p c) :
    transverseContact o a e P Z p b c := by
  obtain ⟨_,⟨u,rfl⟩⟩ := b
  obtain ⟨l,inside⟩ := line_
  let black (i : ℤ) : l.atIndex i ∈ wallCarrier o u := (inside i).1
  let y := oppositeVertex u (l.atIndex 0) (black 0)
  exact ⟨l.atIndex 0,(inside 0).1,y,rfl,(inside 0).2,
    opposite_line_in u l black _ super_ (fun i => (inside i).2) 0⟩

variable [∀ i,Finite (Z i).W]

/-- Every edge of the transverse contact graph admits a red cube
whose base is an actual edge at that black label. -/
theorem red_cube_from_transverse_contact
    (b : EdgeCarrierLabel (D := D) (t := t) o a) (c : Coset P)
    (touch : transverseContact o a e P Z p b c) :
    ∃ x ∈ edgeCarrier o a b, ∃ R : RedCube (Z c.label), ∃ y : Sheets X,
      ∃ edge : (cover X).edge (color X a) (proj X o x,CutLocal.sheet X o x) y,
      R.base = line edge ∧ axisOf edge = a ∧ AtPeripheralOrigin e P Z p c R x.val := by
  obtain ⟨_,⟨u,rfl⟩⟩ := b
  obtain ⟨x,hx,y,read,red,other⟩ := touch
  have at_y : oppositeVertex u x hx = y := Subtype.ext read.symm
  exact ⟨x,hx,red_cube_from_wall_edge e P Z p u x hx c red (at_y.symm ▸ other)⟩

end
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube.transverse_graph_le
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube.red_cube_from_transverse_contact
