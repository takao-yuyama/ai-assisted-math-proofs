import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotFlatCoordinatesUnion
import WellNestedWordProblem.MalnormalSpecialQuotients.LiftedComponentOrbits
import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotFiniteStages

/-! The geometric edge component is uniformly close to the orbit
of its actual stabilizer, since it has finitely many lifted face
orbits. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical CategoryTheory WellNestedWordProblem.MalnormalSpecialQuotients.FaceCover WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.ClusterAction WellNestedWordProblem.CubicalGeometry.Depth
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.MalnormalSpecialQuotients.Superconvex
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

private abbrev Deck := End (Cube.Foot (X := X) (o,0))
private abbrev flat := isFlatCommonFace (D := D) (t := t) (a := a) Z

def flatCarrierStabilizer (u : FlatLift (D := D) (t := t) (a := a) (o := o) Z) : Subgroup (Deck (X := X) (o := o)) :=
  letI := Cube.edgeLabelAction (D := D) (t := t) o a sy ir
  letI := Cube.redLabelAction o e P
  selectedStabilizer (Cube.transverseGraph (D := D) (t := t) o a e P Z p)
    (Cube.transverse_graph_moves o e P Z p loops_at a sy ir)
    (actualFlatLabel Z sy ir e P p loops_at reach u)

theorem flat_component_near_orbit (u : FlatLift (D := D) (t := t) (a := a) (o := o) Z) :
    letI := Cube.developedDeckAction (X := X) o
    ∃ R : ℕ,∀ v : FlatLift (D := D) (t := t) (a := a) (o := o) Z,
      Relation.EqvGen (fun x y : FlatLift (D := D) (t := t) (a := a) (o := o) Z => x ≤ y) u v →
      augmentedOrigin Z v.val ∈ orbitNear (D := metric X o) (augmentedOrigin Z u.val)
        (flatCarrierStabilizer Z sy ir e P p loops_at reach u) R := by
  classical
  let _ : MulAction (Deck (X := X) (o := o)) (sites X o) := Cube.developedDeckAction o
  let field := flat (D := D) (t := t) (a := a) Z
  let foot := AugmentedFoot Z (X := X) (o,0)
  let base := augmentedOrigin Z u.val
  obtain ⟨A,_,represents⟩ := finite_component_orbits field foot u
  let radius (v : FlatLift (D := D) (t := t) (a := a) (o := o) Z) :=
    (metric X o).d (augmentedOrigin Z v.val) base
  refine ⟨A.sup radius,?_⟩
  intro v linked
  obtain ⟨w,hw,g,in_group,moved⟩ := represents v (Quot.eqvGen_sound linked).symm
  let h := projectedDeckEquiv Z g
  have in_stabilizer : h ∈ flatCarrierStabilizer Z sy ir e P p loops_at reach u :=
    (mem_actual_flat_component_stabilizer Z sy ir e P p loops_at reach u g).mpr in_group
  refine ⟨⟨h,in_stabilizer⟩,?_⟩
  have position : (augmentedOrigin Z v.val).val = Cube.word h * (augmentedOrigin Z w.val).val :=
    (congrArg (fun k : FlatLift (D := D) (t := t) (a := a) (o := o) Z => siteCoordinate Z (o,0) k.val) moved.symm).trans
      (site_coordinate_deck Z g w.val)
  change ArtinWords.dist E (augmentedOrigin Z v.val).val (h • base).val ≤ A.sup radius
  rw [Cube.developed_deck_coordinate o h base,position,ArtinHull.translate_dist]
  exact Finset.le_sup (f := radius) hw

omit [Finite I] in
theorem flat_orbit_in_component (u : FlatLift (D := D) (t := t) (a := a) (o := o) Z) :
    letI := Cube.developedDeckAction (X := X) o
    ∀ h : flatCarrierStabilizer Z sy ir e P p loops_at reach u,
      ∃ v : FlatLift (D := D) (t := t) (a := a) (o := o) Z,
        Relation.EqvGen (fun x y : FlatLift (D := D) (t := t) (a := a) (o := o) Z => x ≤ y) u v ∧
          augmentedOrigin Z v.val = h.val • augmentedOrigin Z u.val := by
  let _ : MulAction (Deck (X := X) (o := o)) (sites X o) := Cube.developedDeckAction o
  intro h
  obtain ⟨g,read⟩ := (projectedDeckEquiv (o := o) Z).surjective h.val
  let field := flat (D := D) (t := t) (a := a) Z
  let foot := AugmentedFoot Z (X := X) (o,0)
  let v := movedAt field foot g u
  have in_stabilizer : projectedDeckEquiv Z g ∈ flatCarrierStabilizer Z sy ir e P p loops_at reach u :=
    read.symm ▸ h.property
  have hit := (mem_actual_flat_component_stabilizer Z sy ir e P p loops_at reach u g).mp in_stabilizer
  refine ⟨v,Quot.eqvGen_exact ((fixes_part field foot g u).mpr hit).symm,?_⟩
  apply Subtype.ext
  change siteCoordinate Z (o,0) (deck foot g u.val) = (h.val • augmentedOrigin Z u.val).val
  rw [site_coordinate_deck,read,Cube.developed_deck_coordinate]
  rfl

end
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Stage.flat_component_near_orbit
