import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotStageCarrierGraph
import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotDevelopedStageOrbits
import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinMarkedQuasiconvexReturn

/-! The mapped group of any stage is quasiconvex. The proof uses
the actual support of its flattened lift and cocompactness of
the corresponding based image on that support. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical CategoryTheory WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.CubicalGeometry.Depth WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts WellNestedWordProblem.MalnormalSpecialQuotients.Superconvex
attribute [local instance] WellNestedWordProblem.Geometry.Electric.Combing.toGroup
noncomputable section

variable {G L V I T : Type} [GroupLaw G] [Fintype L] [Finite V] [Finite I]
variable {E : L → L → Prop} {X : Local E V} {o : V} {ev : T → G}
variable {D : Finset (Hyperplane X)} {t : Mask X}
variable (Z : I → Peripheral X)
variable (e : G ≃* loops X o) (P : I → Subgroup G) (p : PeripheralFrame X o Z)
variable [∀ i,Finite (Z i).W]

private abbrev Live := CutLocal.live X o (D : Set (Hyperplane X)) t

variable (C M : ℕ)
variable (chambers : ∀ (k j : Live (D := D) (t := t) (X := X) (o := o)), k ≠ j →
  ∀ x ∈ CutLocal.block X o (D : Set (Hyperplane X)) k.val,
    ∀ y ∈ CutLocal.block X o (D : Set (Hyperplane X)) j.val,
      2*allowance C 0 M+3*C < dist E x.val y.val)
variable (overlap : ∀ r s : Coset P, r ≠ s → OverlapBound (metric X o)
  (peripheralSupport X o e P Z p r) (peripheralSupport X o e P Z p s) (4*C) M)

def stageArrangement : Arrangement (metric X o) (Live (D := D) (t := t) (X := X) (o := o)) (Coset P) C 0 M where
  black b := CutLocal.block X o (D : Set (Hyperplane X)) b.val
  red := peripheralSupport X o e P Z p
  black_convex b arc hs ht i hi := by
    have between : ArtinHull.interval E arc.first.val (arc.v i).val arc.last.val := by
      change (metric X o).d arc.first (arc.v i)+(metric X o).d (arc.v i) arc.last = (metric X o).d arc.first arc.last
      rw [arc.from_first i hi,arc.to_last i hi,arc.endpoints,Nat.add_sub_of_le hi]
    exact ⟨arc.v i,CutLocal.block_convex X o _ _ hs ht (arc.v i) between,((metric X o).refl _).le⟩
  red_convex b arc hs ht i hi :=
    ⟨arc.v i,peripheral_support_convex X o e P Z p b arc hs ht i hi,((metric X o).refl _).le⟩
  red_inside := peripheral_support_convex X o e P Z p
  separated := chambers
  overlaps := by simpa only [Nat.zero_add] using overlap

variable (sy : ∀ a b,E a b → E b a) (ir : ∀ a,¬E a a)
variable (loops_at : ∀ i,p.basedLoops i = (P i).map (inclusion X o e))
variable (reach : ∀ i q, ∃ g,Path (Z i).Y (p i) g q)

variable (hyp : Rips.FourPoint (metric X o) C)
variable (m : Marking ev) (K : ℕ) (word_hyp : Rips.FourPoint (wordDistance m) K)

include chambers overlap sy ir loops_at reach hyp word_hyp in
theorem developed_stage_word_quasiconvex (u : FlatStageLift (D := D) (t := t) (o := o) Z) :
    ∃ Q,IsQuasiconvex m
      ((developedBasedImage Z (isFlatStageFace (D := D) (t := t) Z) u).map (originalDeckHom X o e)) Q := by
  let _ : MulAction (End (Cube.Foot (X := X) (o,0))) (sites X o) := Cube.developedDeckAction o
  let d := stageArrangement (D := D) (t := t) Z e P p C M chambers overlap
  let cut := isFlatStageFace (D := D) (t := t) Z
  let label := flatStageLabel (D := D) (t := t) Z sy ir e P p loops_at reach
  let base := augmentedOrigin Z u.val
  let H := developedBasedImage Z cut u
  let S := cluster d (label u)
  let orbit := Set.range (fun h : H => h.val • base)
  have graph_eq : carrierGraph d = stageCarrierGraph (D := D) (t := t) Z e P p := rfl
  have data (b : Live (D := D) (t := t) (X := X) (o := o) ⊕ Coset P) :
      member d b = stageLabelCarrier Z e P p b := by cases b <;> rfl
  have coordinates (x : sites X o) : x ∈ S ↔
      ∃ v : FlatStageLift (D := D) (t := t) (o := o) Z,
        Relation.EqvGen (fun w v : FlatStageLift (D := D) (t := t) (o := o) Z => w ≤ v) u v ∧
          augmentedOrigin Z v.val = x := by
    have read := stage_component_coordinates Z sy ir e P p loops_at reach u x
    constructor
    · rintro ⟨b,linked,member⟩
      exact read.mpr ⟨b,graph_eq ▸ linked,data b ▸ member⟩
    · intro realized
      obtain ⟨b,linked,member⟩ := read.mp realized
      exact ⟨b,graph_eq.symm ▸ linked,(data b).symm ▸ member⟩
  obtain ⟨R,near⟩ := developed_component_near_orbit Z cut u
  have cv := cluster_quasiconvex d (geodesic X o) hyp (label u)
  have convex : SetConvex (metric X o) orbit (0+25*C+4*R+C) := by
    apply hausdorff (geodesic X o) C hyp S orbit (0+25*C) R cv
    · rintro _ ⟨g,rfl⟩
      obtain ⟨v,linked,coord⟩ := developed_orbit_in_component Z cut u g
      exact ⟨g.val • base,(coordinates _).mpr ⟨v,linked,coord⟩,((metric X o).refl _).trans_le (Nat.zero_le _)⟩
    · intro x hx
      obtain ⟨v,linked,coord⟩ := (coordinates x).mp hx
      obtain ⟨g,dst⟩ := near v linked
      exact ⟨g.val • base,⟨g,rfl⟩,coord ▸ dst⟩
  exact word_quasiconvex_of_deck_orbit X o e m K C word_hyp hyp H base _ convex

variable (root : FreeGroupoid (Stage Z D t))
variable (route : AugmentedFoot Z (X := X) (o,0) ⟶ (stageAmbientFunctor Z).obj root)

omit [Fintype L] [Finite V] [Finite I] [∀ i,Finite (Z i).W] in
theorem stage_deck_range_is_developed :
    (stageDeckHom Z root route).range =
      developedBasedImage Z (isFlatStageFace (D := D) (t := t) Z) (flattenStageLift Z root route) := by
  let F := Frames.basedFunctorMap (stageAmbientFunctor Z) route
  let J := F.range
  have equality : (stageDeckHom Z root route).range = J.map (projectedDeckEquiv Z).toMonoidHom := by
    ext u
    constructor
    · rintro ⟨g,rfl⟩
      exact ⟨F g,⟨g,rfl⟩,rfl⟩
    · rintro ⟨_,⟨g,rfl⟩,rfl⟩
      exact ⟨g,rfl⟩
  exact equality.trans (congrArg (fun h => h.map (projectedDeckEquiv Z).toMonoidHom)
    (stage_range_is_flat Z root route))

include chambers overlap sy ir loops_at reach hyp word_hyp in
theorem actual_stage_quasiconvex :
    ∃ Q,IsQuasiconvex m ((stageDeckHom Z root route).range.map (originalDeckHom X o e)) Q := by
  rw [stage_deck_range_is_developed Z root route]
  exact developed_stage_word_quasiconvex Z e P p C M chambers overlap sy ir loops_at reach hyp
    m K word_hyp (flattenStageLift Z root route)

end
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage.actual_stage_quasiconvex
