import WellNestedWordProblem.CubicalGeometry.FilledColorGluing

/-! The bit in the actual gluing controls cube stabilizers.
A chart cannot meet two fresh directions at a corner, since
the current colour has only one crossing germ there. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.CubicalGeometry.SquarePaths WellNestedWordProblem.CubicalGeometry.WallColoring
attribute [local instance] Electric.Combing.toGroup
set_option maxHeartbeats 1800000
noncomputable section

variable {G U Z : Type} [GroupLaw G] {seeds : List (Set G)}
variable (disc : Discrete seeds) (K : Subgroup G) [K.Normal] (loops : CubicalOrbitLoops seeds disc K)

local notation "Quo" => (G⧸K)
local notation "V" => (FilledOrbitVertex disc K)
local notation "W" => (FilledWall disc K loops)
local notation "XX" => (V×(U×Bool))
local notation "Old" => (oldFilledSite disc K (R:=Bool))

theorem filled_glue_color_rigid {B : Graded V} {k : ℕ} {P : PartialChamberSheets B U}
    {label : W→Z} {N : Z→Finset Z} {paint : (V×U)→Z→Fin (k+1)} {j : Fin (k+1)}
    (S : FilledColorCut disc K loops P label N k paint j)
    (M : FilledBoundaryMatching disc K loops P label N k paint j)
    (D : FilledPanelDynamics disc K loops P label paint)
    (moves : letI := filledColorBoundaryAction disc K loops P label paint j D
      ∀ (g : Quo) b d,M.join (g • b,d)=(g • (M.join (b,d)).1,(M.join (b,d)).2)) :
    letI := filledPanelSiteAction disc K loops P label paint D
    RigidLiftedCubes (Q:=Quo) Prod.fst P.liftedEdge →
    let P' := filledGlueColor disc K loops S M
    let paint' := filledFactorPaint disc K (R:=Bool) paint
    letI := filledPanelSiteAction disc K loops P' label paint'
      (filledGlueDynamics disc K loops S M D moves)
    RigidLiftedCubes (Q:=Quo) Prod.fst P'.liftedEdge := by
  let _ := filledPanelSiteAction disc K loops P label paint D
  intro rigid P' paint'
  let _ := filledPanelSiteAction disc K loops P' label paint'
      (filledGlueDynamics disc K loops S M D moves)
  let reassociate (x : XX) : (V×U)×Bool := (Old x,x.2.2)
  let next (x y : V×U) := ∃ a b : Bool,M.fresh disc K loops (x.1,(x.2,a)) (y.1,(y.2,b))
  have one {x y z : V×U} (left : next x y) (right : next x z) : y.1=z.1 := by
    obtain ⟨a,b,left⟩ := left
    obtain ⟨c,d,right⟩ := right
    obtain ⟨e,source,target,colour,_⟩ := filled_fresh_reads disc K loops M S left
    obtain ⟨f,fromX,toZ,reads,_⟩ := filled_fresh_reads disc K loops M S right
    have same := filled_color_germ_unique_at_site disc K loops S x e f source fromX colour reads
    exact target.symm.trans ((congrArg (filledGermTarget disc K) same).trans toZ)
  let _ : MulAction Quo ((V×U)×Bool) := bitSheetAction
  have projected := bit_sheet_gluing_preserves_cube_rigidity (Q:=Quo) Prod.fst P.liftedEdge next rigid
    (fun _ _ _ _ different _ left right _ _=>different (one left right))
  exact rigid_lifted_cubes_pullback (Q:=Quo) (Prod.fst ∘ Prod.fst) reassociate (fun _ _=>rfl) projected
    (fun {x y} edge=>by
      have parts : P.withConstantBit.edge x.1 y.1 x.2 y.2 ∨ M.fresh disc K loops x y := edge.2
      rcases parts with old|fresh
      · exact .inl ⟨⟨edge.1,old.1⟩,old.2⟩
      · refine .inr ⟨⟨x.2.2,y.2.2,fresh⟩,?_⟩
        have bit := filled_fresh_flips_bit disc K loops M fresh
        intro same
        rw [←same] at bit
        have impossible (b : Bool) : b≠ !b := by cases b <;> decide
        exact impossible _ bit)

end
end WellNestedWordProblem.Geometry.Walls.CubicalCenter

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.filled_glue_color_rigid
