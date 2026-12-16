import WellNestedWordProblem.MalnormalSpecialQuotients.ReachedCutActions
import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotSeparatedCuts
import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotFlatQuasiconvex
import WellNestedWordProblem.MalnormalSpecialQuotients.ActualSideRedPresence

/-! Finitely many based middle groups represent all actual edge
groups, with fullness and quasiconvexity in the original deck coordinates. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical CategoryTheory WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover
open WellNestedWordProblem.MalnormalSpecialQuotients.ClusterAction
noncomputable section

variable {L V I : Type} {E : L → L → Prop} {X : Local E V}
variable (Z : I → Peripheral X) (o : V)

private abbrev Deck := End (Cube.Foot (X := X) (o,0))
private abbrev root (j : ReachedCut Z o) := j.stage.val.root
private abbrev lower (j : ReachedCut Z o) :=
  side (D := j.stage.val.cuts) (t := j.stage.val.sheet) Z j.wall 0
private abbrev upper (j : ReachedCut Z o) :=
  side (D := j.stage.val.cuts) (t := j.stage.val.sheet) Z j.wall 1
private abbrev common (j : ReachedCut Z o) := fun x => lower Z o j x ∧ upper Z o j x
private abbrev parentMap (j : ReachedCut Z o) := stageDeckHom Z (root Z o j) (chosenRoute Z o j.stage)

structure ReachedMiddle where
  cut : ReachedCut Z o
  face : {x // common Z o cut x}
  reachable : Nonempty (root Z o cut ⟶ FreeGroupoid.mk face.val)

instance reached_middle_finite [Finite L] [Finite V] [Finite I] [∀ i, Finite (Z i).W] :
    Finite (ReachedMiddle Z o) := by
  let f (k : ReachedMiddle Z o) : Σ j : ReachedCut Z o, {x // common Z o j x} := ⟨k.cut,k.face⟩
  exact Finite.of_injective f (fun ⟨_,_,_⟩ ⟨_,_,_⟩ h => by cases h; rfl)

def chosenMiddle (k : ReachedMiddle Z o) : Slice (common Z o k.cut) (root Z o k.cut) :=
  ⟨⟨k.face.val,k.reachable.some⟩,k.face.property⟩

def actualMiddleImage (j : ReachedCut Z o) (u : Slice (common Z o j) (root Z o j)) :
    Subgroup (Deck (X := X) (o := o)) :=
  (cutStabilizer (root Z o j) (lower Z o j) (upper Z o j)
    (overlapMiddle (root Z o j) (lower Z o j) (upper Z o j) u)).map (parentMap Z o j)

def reachedMiddleImage (k : ReachedMiddle Z o) : Subgroup (Deck (X := X) (o := o)) :=
  actualMiddleImage Z o k.cut (chosenMiddle Z o k)

theorem actual_middle_image_represented (j : ReachedCut Z o) (u : Slice (common Z o j) (root Z o j)) :
    ∃ (k : ReachedMiddle Z o) (g : Deck (X := X) (o := o)), k.cut = j ∧
      actualMiddleImage Z o j u = (reachedMiddleImage Z o k).map (MulAut.conj g).toMonoidHom := by
  let r := root Z o j
  let A := lower Z o j
  let B := upper Z o j
  let _ := deckAction r A B
  let k : ReachedMiddle Z o := ⟨j,projected (common Z o j) r u,⟨u.val.route⟩⟩
  let v := chosenMiddle Z o k
  obtain ⟨g,moved⟩ := deck_between r (a := v.val) (b := u.val) rfl
  have equivariant : move r A B g (overlapMiddle r A B v) = overlapMiddle r A B u := by
    exact congrArg (CutGraph.Point.middle ∘ inPart (common Z o j) r) (Subtype.ext moved)
  let f := parentMap Z o j
  refine ⟨k,f g,rfl,?_⟩
  have h := MulAction.stabilizer_smul_eq_stabilizer_map_conj g (overlapMiddle r A B v)
  change MulAction.stabilizer (End r) (move r A B g (overlapMiddle r A B v)) = _ at h
  rw [equivariant] at h
  change (MulAction.stabilizer (End r) (overlapMiddle r A B u)).map f =
    ((MulAction.stabilizer (End r) (overlapMiddle r A B v)).map f).map (MulAut.conj (f g)).toMonoidHom
  rw [h,Subgroup.map_map,Subgroup.map_map]
  congr 1
  ext a
  simp only [MonoidHom.comp_apply,MulAut.conj_apply,MulEquiv.coe_toMonoidHom,map_mul,map_inv]

theorem actual_edge_image_represented (j : ReachedCut Z o) (u v : ReachedCutVertex Z o j)
    (edge : (reachedCutGraph Z o j).Adj u v) :
    ∃ (k : ReachedMiddle Z o) (g : Deck (X := X) (o := o)), k.cut = j ∧
      ((cutStabilizer (root Z o j) (lower Z o j) (upper Z o j) u ⊓
        cutStabilizer (root Z o j) (lower Z o j) (upper Z o j) v).map (parentMap Z o j)) =
        (reachedMiddleImage Z o k).map (MulAut.conj g).toMonoidHom := by
  have find (x : Overlap (pull (root Z o j) (lower Z o j)) (pull (root Z o j) (upper Z o j))) :
      ∃ (k : ReachedMiddle Z o) (g : Deck (X := X) (o := o)), k.cut = j ∧
      (cutStabilizer (root Z o j) (lower Z o j) (upper Z o j) (.middle x)).map (parentMap Z o j) =
        (reachedMiddleImage Z o k).map (MulAut.conj g).toMonoidHom := by
    induction x using Quot.ind with
    | _ w => exact actual_middle_image_represented Z o j w
  cases edge with
  | left x => simpa only [left_edge_stabilizer] using find x
  | right x => simpa only [right_edge_stabilizer] using find x
  | fromLeft x =>
    rw [inf_comm,left_edge_stabilizer]
    exact find x
  | fromRight x =>
    rw [inf_comm,right_edge_stabilizer]
    exact find x

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.CubicalGeometry.Depth WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts
attribute [local instance] Electric.Combing.toGroup

variable {G T : Type} [GroupLaw G] [Fintype L] [Finite V] [Fintype I]
variable [∀ i, Finite (Z i).W] {ev : T → G}
variable (e : G ≃* loops X o) (P : I → Subgroup G) (p : PeripheralFrame X o Z)
variable (geo : ArtinWall.SeparatedGeometry X o e P Z p)
variable (sy : ∀ a b, E a b → E b a) (ir : ∀ a, ¬E a a)

include geo sy ir in
theorem reached_middle_word_quasiconvex (m : Marking ev) (C : ℕ)
    (hyp : Rips.FourPoint (wordDistance m) C) (k : ReachedMiddle Z o) :
    ∃ Q, IsQuasiconvex m ((reachedMiddleImage Z o k).map (originalDeckHom X o e)) Q := by
  let j := k.cut
  let u := chosenMiddle Z o k
  let route := chosenRoute Z o j.stage
  have read := actual_middle_stabilizer_projects Z (root Z o j) route j.fresh sy ir e P p
    geo.frameLoops geo.peripheralConnected u
  have same : reachedMiddleImage Z o k =
      flatCarrierStabilizer Z sy ir e P p geo.frameLoops geo.peripheralConnected
        (flattenCommonLift Z (root Z o j) route j.fresh u) := read
  rw [same]
  exact flat_carrier_word_quasiconvex Z sy ir e P p geo.frameLoops geo.peripheralConnected
    geo.delta geo.overlapSmall geo.hyperbolic
    (fun a x y u v edge₁ edge₂ eq near => geo.wallSeparation a x y u v edge₁ edge₂ eq
      (near.trans (Nat.add_le_add_left (le_max_right ..) _)))
    (fun k l diff x hx y hy => (Nat.add_le_add_left (le_max_right _ _) _).trans_lt
      (geo.chamberSeparation j.stage.val.cuts j.stage.val.sheet k l diff x hx y hy))
    geo.overlap₄ m C hyp (flattenCommonLift Z (root Z o j) route j.fresh u)

include geo sy ir in
theorem reached_middle_full (k : ReachedMiddle Z o) :
    letI := Cube.redLabelAction o e P
    TreeFilling.Full (MulAction.stabilizer (Deck (X := X) (o := o)) : Coset P → Subgroup _) (reachedMiddleImage Z o k) := by
  let j := k.cut
  exact actual_middle_full Z sy ir e P p geo.frameLoops geo.peripheralConnected (root Z o j)
    (chosenRoute Z o j.stage) j.fresh geo.delta geo.overlapSmall geo.overlapLarge geo.hyperbolic
    geo.enough geo.wallSeparation (geo.chamberSeparation j.stage.val.cuts j.stage.val.sheet)
    geo.overlap₄ geo.overlap₈ geo.superconvex geo.cosetsSeparated (chosenMiddle Z o k)

end
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage.actual_edge_image_represented
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage.reached_middle_word_quasiconvex
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage.reached_middle_full
