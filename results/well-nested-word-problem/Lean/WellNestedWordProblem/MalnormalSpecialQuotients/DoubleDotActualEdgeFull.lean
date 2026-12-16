import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotCommonStabilizerTransport
import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotAllTransverseFull
import WellNestedWordProblem.MalnormalSpecialQuotients.StabilizerFullness

/-! Every actual edge group of the cut is full with respect to
the peripheral stabilizers of the ambient parity group. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical CategoryTheory WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.MalnormalSpecialQuotients.ClusterAction WellNestedWordProblem.CubicalGeometry.Depth
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts WellNestedWordProblem.MalnormalSpecialQuotients.Superconvex
attribute [local instance] WellNestedWordProblem.Geometry.Electric.Combing.toGroup
noncomputable section

variable {G L V I : Type} [GroupLaw G] [Fintype L] [Finite V] [Fintype I]
variable {E : L → L → Prop} {X : Local E V} {o : V}
variable {D : Finset (Hyperplane X)} {t : Mask X} {a : Hyperplane X}
variable (Z : I → Peripheral X)
variable (sy : ∀ a b,E a b → E b a) (ir : ∀ a,¬E a a)
variable (e : G ≃* loops X o) (P : I → Subgroup G) (p : PeripheralFrame X o Z)
variable [∀ i,Finite (Z i).W]
variable (loops_at : ∀ i,p.basedLoops i = (P i).map (inclusion X o e))
variable (reach : ∀ i q, ∃ g,Path (Z i).Y (p i) g q)

variable (root : FreeGroupoid (Stage Z D t))
variable (start : AugmentedFoot Z (X := X) (o,0) ⟶ (stageAmbientFunctor Z).obj root)
variable (fresh : a ∉ D)

private abbrev Deck := End (Cube.Foot (X := X) (o,0))
private abbrev uSide (a : Hyperplane X) := side (D := D) (t := t) Z a 0
private abbrev vSide (a : Hyperplane X) := side (D := D) (t := t) Z a 1
private abbrev stab (a : Hyperplane X) (root : FreeGroupoid (Stage Z D t)) := cutStabilizer root (uSide (D := D) (t := t) Z a) (vSide Z a)

variable (C M N : ℕ)
variable (hyp : Rips.FourPoint (metric X o) C) (largeM : 8*C ≤ M)
variable (spread : ArtinWall.WallOriginsSeparate X o (2*allowance C 0 M+max N (3*C)))
variable (chambers : ∀ (k j : CutLocal.live X o (D : Set (Hyperplane X)) t), k ≠ j →
  ∀ x ∈ CutLocal.block X o (D : Set (Hyperplane X)) k.val,
    ∀ y ∈ CutLocal.block X o (D : Set (Hyperplane X)) j.val, 2*allowance C 0 M+max N (3*C) < dist E x.val y.val)
variable (overlap : ∀ r s : Coset P, r ≠ s → OverlapBound (metric X o)
  (peripheralSupport X o e P Z p r) (peripheralSupport X o e P Z p s) (4*C) M)
variable (overlap' : ∀ r s : Coset P, r ≠ s → OverlapBound (metric X o)
  (peripheralSupport X o e P Z p r) (peripheralSupport X o e P Z p s) (8*C) N)
variable (super_ : ∀ i,ContainsLines (metric X o) (p.support i))
variable (unique_coset : ∀ u v : Coset P,
  Infinite (MulAction.stabilizer G u ⊓ MulAction.stabilizer G v : Subgroup G) → u = v)

include sy ir loops_at reach fresh hyp largeM spread chambers overlap overlap' super_ unique_coset in
theorem actual_middle_full (u : Slice (fun x : Stage Z D t => side Z a 0 x ∧ side Z a 1 x) root) :
    letI := Cube.redLabelAction o e P
    TreeFilling.Full (MulAction.stabilizer (Deck (X := X) (o := o)) : Coset P → Subgroup _)
      ((stab Z a root (overlapMiddle root (uSide Z a) (vSide Z a) u)).map (stageDeckHom Z root start)) := by
  let _ : MulAction (Deck (X := X) (o := o)) (Coset P) := Cube.redLabelAction o e P
  let _ : MulAction (Deck (X := X) (o := o)) (Cube.EdgeCarrierLabel (D := D) (t := t) o a) :=
    Cube.edgeLabelAction o a sy ir
  let R := actualFlatLabel Z sy ir e P p loops_at reach (flattenCommonLift Z root start fresh u)
  let T := Cube.transverseGraph (D := D) (t := t) o a e P Z p
  let move := Cube.transverse_graph_moves (D := D) (t := t) o e P Z p loops_at a sy ir
  let family := (MulAction.stabilizer (Deck (X := X) (o := o)) : Coset P → Subgroup _)
  have exact_image :
      (stab Z a root (overlapMiddle root (uSide Z a) (vSide Z a) u)).map (stageDeckHom Z root start) =
        selectedStabilizer T move R :=
    actual_middle_stabilizer_projects Z root start fresh sy ir e P p loops_at reach u
  apply Eq.mpr (congrArg (TreeFilling.Full family) exact_image)
  apply TreeFilling.full_of_stabilizer_intersections (selectedStabilizer T move R)
  intro c infinite
  exact Cube.all_transverse_components_full o e P Z p loops_at a sy ir C M N hyp largeM
    spread chambers overlap overlap' super_ unique_coset R c infinite

include sy ir loops_at reach fresh hyp largeM spread chambers overlap overlap' super_ unique_coset in
/-- The same fullness applies to the stabilizer of each subdivided
incidence edge of the actual cut. -/
theorem actual_cut_edge_full (x y : CutNode root (uSide Z a) (vSide Z a))
    (edge : (Cut root (uSide Z a) (vSide Z a)).Adj x y) :
    letI := Cube.redLabelAction o e P
    TreeFilling.Full (MulAction.stabilizer (Deck (X := X) (o := o)) : Coset P → Subgroup _)
      ((stab Z a root x ⊓ stab Z a root y).map (stageDeckHom Z root start)) := by
  let B := uSide (D := D) (t := t) Z a
  let Q := vSide (D := D) (t := t) Z a
  have middle (k : Overlap (pull root B) (pull root Q)) :
      letI := Cube.redLabelAction o e P
      TreeFilling.Full (MulAction.stabilizer (Deck (X := X) (o := o)) : Coset P → Subgroup _)
        ((stab Z a root (.middle k)).map (stageDeckHom Z root start)) := by
    induction k using Quot.ind with
    | _ u =>
      exact actual_middle_full Z sy ir e P p loops_at reach root start fresh C M N
        hyp largeM spread chambers overlap overlap' super_ unique_coset u
  cases edge with
  | left k => simpa only [stab,left_edge_stabilizer] using middle k
  | right k => simpa only [stab,right_edge_stabilizer] using middle k
  | fromLeft k =>
    rw [inf_comm,left_edge_stabilizer]
    exact middle k
  | fromRight k =>
    rw [inf_comm,right_edge_stabilizer]
    exact middle k

end
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage.actual_cut_edge_full
