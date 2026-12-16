import WellNestedWordProblem.MalnormalSpecialQuotients.ProperMarkedFrameDual

/-! The finite list of wall representatives itself supplies
every frame slot needed to realize distinct indexed cuts. -/
namespace WellNestedWordProblem.Geometry.Walls

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.Walls.CubicalCenter
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {G W T : Type} [GroupLaw G] [MulAction G W] {ev : T→G}
variable (r : List W)

abbrev WallFrame := Equiv.Perm (Option (Fin r.length))

def wallFrameSide (side : W→G→Bool) :
    (W×WallFrame r) → (G×WallFrame r) → Bool :=
  framedWallSide side (fun _ : Option (Fin r.length)=>1) (Option.map r.get)
    (fun p : WallFrame r=>p none)

set_option maxHeartbeats 1000000 in
theorem proper_dual_realizes_indexed_wall_bank
    (side : W→G→Bool) (m : Marking ev) (C : ℕ) (hyp : Rips.FourPoint (wordDistance m) C)
    (natural : ∀ (g : G) (w : W) (x : G),side (g • w) (g*x)=side w x)
    (finite : ∀ x y : G,(physicalSeparators side x y).Finite)
    (proper : ∀ R, {g : G | (physicalSeparators side 1 g).ncard≤R}.Finite)
    (covers : ∀ w : W,∃ u∈r,∃ g : G,w=g • u)
    (qc : ∀ w∈r,∃ R,SetConvex (wordDistance m) (MulAction.stabilizer G w : Set G) R) :
    letI := WNPlane.projectLaw (G×WallFrame r)
    let trace (w : W) : Set (G×WallFrame r) := {g | wallFrameSide r side (w,1) g=true}
    ∃ seeds : List (Set (G×WallFrame r)),∃ _ : Discrete seeds,
      Nonempty (LocalFamily seeds) ∧ (∀ c : Finset (Orientation seeds), Good c → Finite (stabilizer c)) ∧
      (∀ w : W,trace w∈orbits seeds) ∧
      ∀ {w v : W},w≠v → trace w≠trace v ∧ trace w≠(trace v)ᶜ := by
  classical
  let I := Option (Fin r.length)
  let Q := WallFrame r
  let anchor (_ : I) : G := 1
  let tag : I→Option W := Option.map r.get
  let slot (p : Q) := p none
  have tagged (w : W) : ∃ (i : I) (g : G) (z : W),tag i=some z ∧ g • z=w := by
    obtain ⟨u,hu,g,rfl⟩ := covers w
    obtain ⟨i,read⟩ := List.mem_iff_get.mp hu
    exact ⟨some i,g,u,congrArg some read,rfl⟩
  exact proper_dual_for_marked_frames side anchor tag slot m C hyp natural finite proper r covers qc rfl rfl
    (permutations_supply_all_slots (none : I)) tagged (fun _=>⟨none,rfl,rfl⟩)

theorem original_slice_reads_indexed_wall (side : W→G→Bool) (w : W) (g : G) :
    wallFrameSide r side (w,1) (g,1)=side w g := by
  simp [wallFrameSide,framedWallSide,wallOnMarkedSite]

end
end WellNestedWordProblem.Geometry.Walls

#print axioms WellNestedWordProblem.Geometry.Walls.proper_dual_realizes_indexed_wall_bank
