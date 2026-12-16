import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotFlatCocompact
import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinMarkedQuasiconvexReturn

/-! The orbit of an actual lifted edge stabilizer is quasiconvex
in the developed geometry and in the original word metric. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical CategoryTheory WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.CubicalGeometry.Depth
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts WellNestedWordProblem.MalnormalSpecialQuotients.Superconvex
attribute [local instance] WellNestedWordProblem.Geometry.Electric.Combing.toGroup
noncomputable section

variable {G L V I : Type} [GroupLaw G] [Fintype L] [Finite V] [Finite I]
variable {E : L → L → Prop} {X : Local E V} {o : V}
variable {D : Finset (Hyperplane X)} {t : Mask X} {a : Hyperplane X}
variable (Z : I → Peripheral X)
variable (sy : ∀ a b,E a b → E b a) (ir : ∀ a,¬E a a)
variable (e : G ≃* loops X o) (P : I → Subgroup G) (p : PeripheralFrame X o Z)
variable [∀ i,Finite (Z i).W]
variable (loops_at : ∀ i,p.basedLoops i = (P i).map (inclusion X o e))
variable (reach : ∀ i q, ∃ g,Path (Z i).Y (p i) g q)

variable (C M : ℕ) (hyp : Rips.FourPoint (metric X o) C)
variable (spread : ArtinWall.WallOriginsSeparate X o (2*allowance C 0 M+3*C))
variable (chambers : ∀ (k j : CutLocal.live X o (D : Set (Hyperplane X)) t), k ≠ j →
  ∀ x ∈ CutLocal.block X o (D : Set (Hyperplane X)) k.val,
    ∀ y ∈ CutLocal.block X o (D : Set (Hyperplane X)) j.val,
      2*allowance C 0 M+3*C < dist E x.val y.val)
variable (overlap : ∀ r s : Coset P, r ≠ s → OverlapBound (metric X o)
  (peripheralSupport X o e P Z p r) (peripheralSupport X o e P Z p s) (4*C) M)

include M hyp spread chambers overlap in
theorem flat_carrier_orbit_quasiconvex (root : FlatLift (D := D) (t := t) (a := a) (o := o) Z) :
    letI := Cube.developedDeckAction (X := X) o
    let H := flatCarrierStabilizer Z sy ir e P p loops_at reach root
    ∃ Q,SetConvex (metric X o) (Set.range (fun h : H => h.val • augmentedOrigin Z root.val)) Q := by
  let _ : MulAction (End (Cube.Foot (X := X) (o,0))) (sites X o) := Cube.developedDeckAction o
  let base := augmentedOrigin Z root.val
  let H := flatCarrierStabilizer Z sy ir e P p loops_at reach root
  let T := Cube.transverseGraph (D := D) (t := t) o a e P Z p
  let d := Cube.edgeArrangement o a e P Z p C M spread chambers overlap
  let label := actualFlatLabel (D := D) (t := t) (a := a) Z sy ir e P p loops_at reach
  let S := selectedCluster d T (label root)
  let orbit := Set.range (fun g : H => g.val • base)
  have inside : T ≤ carrierGraph d := Cube.transverse_graph_le o a e P Z p C M spread chambers overlap
  have carrier_eq (b : Cube.EdgeCarrierLabel (D := D) (t := t) o a ⊕ Coset P) :
      member d b = flatLabelCarrier Z e P p b := by cases b <;> rfl
  have read (x : sites X o) : x ∈ S ↔
      ∃ v : FlatLift (D := D) (t := t) (a := a) (o := o) Z,
        Relation.EqvGen (fun x y : FlatLift (D := D) (t := t) (a := a) (o := o) Z => x ≤ y) root v ∧
          augmentedOrigin Z v.val = x := by
    have ff := flat_component_coordinates Z sy ir e P p loops_at reach root x
    constructor
    · rintro ⟨b,path,here⟩
      exact ff.mpr ⟨b,path,carrier_eq b ▸ here⟩
    · intro hi
      obtain ⟨b,path,here⟩ := ff.mp hi
      exact ⟨b,path,(carrier_eq b).symm ▸ here⟩
  have cv := selected_cluster_quasiconvex d T inside (geodesic X o) hyp (label root)
  obtain ⟨R,near⟩ := flat_component_near_orbit Z sy ir e P p loops_at reach root
  refine ⟨0+25*C+4*R+C,hausdorff (geodesic X o) C hyp S orbit _ R cv ?_ ?_⟩
  · rintro _ ⟨g,rfl⟩
    obtain ⟨v,joined,coord⟩ := flat_orbit_in_component Z sy ir e P p loops_at reach root g
    refine ⟨g.val • base,?_,((metric X o).refl _).trans_le (Nat.zero_le _)⟩
    exact (read _).mpr ⟨v,joined,coord⟩
  · intro x hx
    obtain ⟨v,joined,coord⟩ := (read x).mp hx
    obtain ⟨g,dst⟩ := near v joined
    exact ⟨g.val • base,⟨g,rfl⟩,coord ▸ dst⟩

variable {T : Type} {ev : T → G} (m : Marking ev)

include hyp spread chambers overlap in
theorem flat_carrier_word_quasiconvex (K : ℕ) (word_hyp : Rips.FourPoint (wordDistance m) K)
    (root : FlatLift (D := D) (t := t) (a := a) (o := o) Z) :
    ∃ Q,IsQuasiconvex m
      ((flatCarrierStabilizer Z sy ir e P p loops_at reach root).map (originalDeckHom X o e)) Q := by
  obtain ⟨Q,near⟩ := flat_carrier_orbit_quasiconvex Z sy ir e P p loops_at reach C M hyp spread chambers overlap root
  exact word_quasiconvex_of_deck_orbit X o e m K C word_hyp hyp _ (augmentedOrigin Z root.val) Q near

end
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage.flat_carrier_word_quasiconvex
