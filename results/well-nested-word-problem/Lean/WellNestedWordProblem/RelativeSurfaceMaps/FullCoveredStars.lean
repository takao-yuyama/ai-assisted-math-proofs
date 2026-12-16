import WellNestedWordProblem.RelativeSurfaceMaps.CleanTreeStars
import WNGraphPairNonnormalDeletion
import WNGraphPairFreeProductBasis

/-! A full peripheral star of a noncyclic vertex remains relatively
freely indecomposable in every finite-index lift. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.CoverPorts

open MullerSchupp.GroupTree WellNestedWordProblem.BassSerre WellNestedWordProblem.BassSerre.CyclicVertex WNPlane.FreeFactors
open WellNestedWordProblem.GraphPair.Whitehead WellNestedWordProblem.GraphPair.Whitehead.BoundaryCut WellNestedWordProblem.GraphPair.Whitehead.Sheets
open WellNestedWordProblem.GraphPair.Whitehead.TreeRay
attribute [local instance] WNPlane.projectInstance

noncomputable section

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq E] [Nontrivial E]

theorem full_cover_lines (w : Multiword I E) (H : Subgroup (FreeGroup E)) [H.FiniteIndex]
    (min : Minimal w) (unsplit : ¬ HasFreeSplitting w) :
    IndecomposableFlags H (id : Lines w → Lines w) := by
  classical
  intro L R gl gr nl nr e elliptic
  obtain ⟨A, fin, f, b, ⟨i, hi⟩, ⟨j, hj⟩, left, right⟩ :=
    basis_of_factors H.subtype Subtype.val_injective e
  have carried (x : FreeGroup E) (t : Tag w) :
      ∃ (k : FreeGroup A) (v : Bool),
        k⁻¹ * f (elevated w H x t) * k ∈ sideSubgroup b v := by
    let line := lineOf (cyclicNext w) (cyclicDir w) x t
    have fixes : elevated w H x t ∈ MulAction.stabilizer H line := by
      change elevated w H x t ∈ MulAction.stabilizer H (lineOf (cyclicNext w) (cyclicDir w) x t)
      rw [elevation_stabilizer w H min]
      exact Subgroup.mem_zpowers _
    obtain ⟨k, side⟩ := elliptic line
    let g := f (e.symm k)
    have transport (y : H) : g⁻¹ * f y * g = f (e.symm (k⁻¹ * e y * k)) := by simp [g]
    rcases side with leftSide | rightSide
    · obtain ⟨v, hv⟩ := leftSide _ fixes
      exact ⟨g, true, by rw [transport, ← hv]; exact left v⟩
    · obtain ⟨v, hv⟩ := rightSide _ fixes
      exact ⟨g, false, by rw [transport, ← hv]; exact right v⟩
  have same := GraphPair.Whitehead.Sheets.full_cover_colors w H min unsplit f b carried i j
  simp [hi, hj] at same

section Tree

variable {G V X : Type} [Group G] {T : Rooted V} {a : Action G V T}
variable {d : Domain a} {o : Orbit a} {z : ∀ q, Rim (a := a) (representative d q)}
variable {w : Multiword (Ports d o) X} (mark : Marked d o z w)
variable [Fintype (Ports d o)] [Fintype X] [DecidableEq X] [Nontrivial X]

theorem marked_full_cover_neighbors (min : Minimal w) (live : ∀ i, 0 < (w i).length)
    (no : NoInversion a)
    (span : ∀ q (h : Rim (a := a) (representative d q)), ∃ n : ℤ, z q ^ n = h)
    (H : Subgroup (FreeGroup X)) [H.FiniteIndex] (unsplit : ¬HasFreeSplitting w) :
    letI := coveredNeighborAction mark H
    IndecomposableFlags H (id : Neighbors T (d.point o) → Neighbors T (d.point o)) := by
  let _ := coveredNeighborAction mark H
  let f := markedNeighbors mark min live no span
  have eqv (h : H) (x : Lines w) : f (h • x) = h • f x :=
    marked_neighbors_move mark min live no span (h : FreeGroup X) x
  have moves (h : H) (y : Neighbors T (d.point o)) :
      f.symm (h • y) = (MulEquiv.refl H) h • f.symm y := by
    apply f.injective
    calc
      f (f.symm (h • y)) = h • y := f.apply_symm_apply _
      _ = h • f (f.symm y) := congrArg (fun x : Neighbors T (d.point o) => h • x)
        (f.apply_symm_apply y).symm
      _ = f ((MulEquiv.refl H) h • f.symm y) := (eqv h _).symm
  exact WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies.indecomposable_flags_of_equiv (MulEquiv.refl H) f.symm moves
    (full_cover_lines w H min unsplit)

include mark in
/-- Relative noncyclic vertex stars retain their indecomposability
on all actual conjugate lifts, including nonnormal finite covers. -/
theorem full_covered_lift (min : Minimal w) (live : ∀ i, 0 < (w i).length)
    (no : NoInversion a)
    (span : ∀ q (h : Rim (a := a) (representative d q)), ∃ n : ℤ, z q ^ n = h)
    (M : Subgroup G) [M.FiniteIndex] (g : G) (unsplit : ¬HasFreeSplitting w) :
    let v := a.act g (d.point o)
    letI := neighborAction (coverAction a M) v
    IndecomposableFlags (Fix (coverAction a M) v) (id : Neighbors T v → Neighbors T v) := by
  let v := a.act g (d.point o)
  let H := Fix (coverAction a M) v
  let U := M.comap (movedVertexMap mark g)
  let _ := neighborAction (coverAction a M) v
  let _ := coveredNeighborAction mark U
  let b : H ≃* U := coverFixBasis M (movedMarkedBasis mark g)
  let f := (movedNeighbors (a := a) g (d.point o)).symm
  have moves (h : H) (y : Neighbors T v) : f (h • y) = b h • f y :=
    cover_neighbor_coordinate_move mark M g h y
  exact WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies.indecomposable_flags_of_equiv b f moves
    (marked_full_cover_neighbors mark min live no span U unsplit)

end Tree

end

end WellNestedWordProblem.RelativeSurfaceMaps.CoverPorts

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.CoverPorts.full_cover_lines
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.CoverPorts.full_covered_lift
