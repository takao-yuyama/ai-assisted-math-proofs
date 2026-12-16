import WellNestedWordProblem.MalnormalSpecialQuotients.SharedWallsProjection
import WellNestedWordProblem.MalnormalSpecialQuotients.ConvexWallOrigins

/-! Coordinate length between origins of common physical walls. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge
open WellNestedWordProblem.Geometry WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts
noncomputable section

variable {L V : Type} {E : L → L → Prop} {X : Local E V} {o : V}

private theorem ambient_carrier_convex {A : Set (sites X o)} (convex : Convex (metric X o) A) :
    Convex (wordMetric E) (Subtype.val '' A) := by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨z,hz,rfl⟩ y between
  let y' : sites X o := ⟨y,metric_convex X o x.property z.property between⟩
  exact ⟨y',convex x hx z hz y' between,rfl⟩

private theorem cuts_iff_cuts_ambient (w : PhysicalWall E) (A : Set (sites X o)) :
    wallCuts w A ↔ ∃ x ∈ Subtype.val '' A, ∃ y ∈ Subtype.val '' A,
      physicalSide E w.1 w.2 x ≠ physicalSide E w.1 w.2 y := by
  constructor
  · intro cuts
    obtain ⟨x,hx,sideX⟩ := cuts false
    obtain ⟨y,hy,sideY⟩ := cuts true
    exact ⟨x.val,⟨x,hx,rfl⟩,y.val,⟨y,hy,rfl⟩,by rw [sideX,sideY]; decide⟩
  · rintro ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,opposite⟩ s
    by_cases side : physicalSide E w.1 w.2 x.val = s
    · exact ⟨x,hx,side⟩
    · refine ⟨y,hy,?_⟩
      cases s <;> cases h₁ : physicalSide E w.1 w.2 x.val <;>
        cases h₂ : physicalSide E w.1 w.2 y.val <;> simp_all

set_option maxHeartbeats 800000 in
/-- Every physical separator of colour `a` between two common wall
origins is crossed by both carriers. Thus their `a`-coordinate distance
is bounded by the uniform size of the common wall family. -/
theorem common_wall_origin_coordinate_bound [Fintype L] [Finite V]
    (X : Local E V) (o : V) (ir : ∀ a, ¬E a a)
    (A B : Set (sites X o)) (nonA : A.Nonempty) (nonB : B.Nonempty)
    (convexA : Convex (metric X o) A) (convexB : Convex (metric X o) B)
    (C M : ℕ) (hyper : Rips.FourPoint (metric X o) C) (overlap : OverlapBound (metric X o) A B C M)
    (a : L) (u v : Artin E)
    (uA : wallCuts ⟨a,QuotientGroup.mk u⟩ A) (uB : wallCuts ⟨a,QuotientGroup.mk u⟩ B)
    (vA : wallCuts ⟨a,QuotientGroup.mk v⟩ A) (vB : wallCuts ⟨a,QuotientGroup.mk v⟩ B) :
    coordDist E a u v ≤ Fintype.card L*((finite_ball E (2*max C M+1)).toFinset.card) := by
  classical
  obtain ⟨common,bound,contains⟩ :=
    uniformly_finite_shared_physical_walls X o ir A B nonA nonB convexA convexB C M hyper overlap
  obtain ⟨word,read,minimal,_⟩ := geodesic_word E u v
  have finish : u*eval E word = v := by rw [read,mul_inv_cancel_left]
  obtain ⟨walls,count,separates⟩ := minimal_physical_crossing_enumeration E a (ir a) u word minimal
  let embed : Index E a ↪ PhysicalWall E :=
    ⟨Sigma.mk a,fun _ _ h => eq_of_heq (Sigma.mk.inj_iff.mp h).2⟩
  suffices subset : walls.map embed ⊆ common by
    rw [coordinate_count E a u v word read minimal,←count,←Finset.card_map embed]
    exact (Finset.card_le_card subset).trans bound
  intro z hz
  obtain ⟨q,hq,rfl⟩ := Finset.mem_map.mp hz
  have apart := separates q hq
  rw [finish] at apart
  have cross {D : Set (sites X o)} (convex : Convex (metric X o) D)
      (originU : wallCuts ⟨a,QuotientGroup.mk u⟩ D) (originV : wallCuts ⟨a,QuotientGroup.mk v⟩ D) :
      wallCuts ⟨a,q⟩ D := by
    let U : PhysicalWall E := ⟨a,QuotientGroup.mk u⟩
    let V : PhysicalWall E := ⟨a,QuotientGroup.mk v⟩
    let W : PhysicalWall E := ⟨a,q⟩
    have Ucut := (cuts_iff_cuts_ambient (X := X) (o := o) U D).mp originU
    have Vcut := (cuts_iff_cuts_ambient (X := X) (o := o) V D).mp originV
    exact (cuts_iff_cuts_ambient (X := X) (o := o) W D).mpr
      (convex_carrier_cuts_intervening_wall E a q (ir a) (ambient_carrier_convex convex)
        (u := u) (v := v) apart Ucut Vcut)
  have cA : wallCuts (X := X) (o := o) (⟨a,q⟩ : PhysicalWall E) A := cross (D := A) convexA uA vA
  have cB : wallCuts (X := X) (o := o) (⟨a,q⟩ : PhysicalWall E) B := cross (D := B) convexB uB vB
  change (⟨a,q⟩ : PhysicalWall E) ∈ common
  exact contains ⟨a,q⟩ cA cB

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.common_wall_origin_coordinate_bound
