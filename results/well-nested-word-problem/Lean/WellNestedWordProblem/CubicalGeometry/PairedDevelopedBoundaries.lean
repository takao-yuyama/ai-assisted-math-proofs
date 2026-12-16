import WellNestedWordProblem.CubicalGeometry.OppositeFilledBanks
import WellNestedWordProblem.CubicalGeometry.DevelopedBoundaryCutComponent

/-! Matching the full descending type at one crossing matches
both developed boundaries along their entire cut components. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.CubicalGeometry.SquarePaths WellNestedWordProblem.CubicalGeometry.WallColoring Relation SimpleGraph
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {G U : Type} [GroupLaw G] {seeds : List (Set G)}
variable (disc : Discrete seeds) (K : Subgroup G) (loops : CubicalOrbitLoops seeds disc K)

local notation "V" => (FilledOrbitVertex disc K)
local notation "E" => (FilledOrbitGerm disc K)
local notation "H" => (filledOrbitGraph disc K loops)
local notation "Bank" => (filledWallBank disc K loops)
local notation "W" => (FilledWall disc K loops)
local notation "Wall" => (filledWallOfGerm disc K loops)
local notation "Src" => (filledGermSource disc K)
local notation "Dst" => (filledGermTarget disc K)
local notation "Rev" => (reverseFilledGerm disc K)

theorem paired_developed_boundaries_are_opposite
    (geometry : FilledSquareGeometry disc K) (embed : CellsEmbedded seeds K)
    {B : Graded V} (P : PartialChamberSheets B U)
    (edges : B.edge=(H).Adj) (r k : ℕ) {Z : Type} (label : W→Z) (N : Z→Finset Z)
    (near : ∀ a b,(filledWallProximity disc K loops r).Adj a b → label b∈N (label a))
    (paint : (V×U)→Z→Fin (k+1)) (j : Fin (k+1))
    (proper : ∀ x a b,b∈N a → paint x a≠paint x b)
    (higher : ∀ {x y},P.liftedEdge x y → ∀ e : E,Src e=x.1 → Dst e=y.1 → j<paint x (label (Wall e)))
    (matched : ∀ {x y},P.liftedEdge x y → ∀ e : E,Src e=x.1 → Dst e=y.1 →
      Same N (k+1) (paint x) (paint y) (label (Wall e)))
    (totalHigher : ∀ (x : V×U) (e : E),Src e=x.1 →
      j<paint x (label (Wall e)) → ∃ s : U,P.liftedEdge x (Dst e,s))
    {x y : V×U} {f : E} (source : Src f=x.1) (target : Dst f=y.1)
    (left : filledBankCrossingMissing disc K loops P f x)
    (right : filledBankCrossingMissing disc K loops P (Rev f) y)
    (colourX : paint x (label (Wall f))=j)
    (same : Same N (k+1) (paint x) (paint y) (label (Wall f))) :
    ∀ v : Bank f,
      (∃ s : U,ReflTransGen P.liftedEdge x (v.val,s) ∧
        filledBankCrossingMissing disc K loops P f (v.val,s)) ↔
      ∃ t : U,ReflTransGen P.liftedEdge y ((filledBankMate disc K loops f v).val,t) ∧
        filledBankCrossingMissing disc K loops P (Rev f) ((filledBankMate disc K loops f v).val,t) := by
  intro v
  let a : Bank f := ⟨x.1,missing_filled_bank_crossing_is_in_bank disc K loops P left⟩
  let b : Bank (Rev f) := ⟨y.1,missing_filled_bank_crossing_is_in_bank disc K loops P right⟩
  let Kx (w : W) := j<paint x (label w)
  let Ky (w : W) := j<paint y (label w)
  have sameWall : Wall (Rev f)=Wall f := filled_wall_of_reverse_germ disc K loops f
  have sameRev : Same N (k+1) (paint x) (paint y) (label (Wall (Rev f))) := by rw [sameWall]; exact same
  have colourY : paint y (label (Wall f))=j := (same.color N).symm.trans colourX
  have colourAtRev : paint y (label (Wall (Rev f)))=j := by rw [sameWall,colourY]
  have eqCut : filledBankCutGraph disc K loops (Rev f) Kx=filledBankCutGraph disc K loops (Rev f) Ky := by
    simpa only [sameWall,colourX,colourY] using filled_bank_cut_graph_eq_of_boundary_type disc K loops
      label N r k near (Rev f) (paint x) (paint y) (proper x) (proper y) sameRev
  let Φ := filledBankCutMateIso disc K loops geometry embed f Kx
  have atBase : filledBankMate disc K loops f a=b := Subtype.ext
    ((filled_bank_mate_of_crossing disc K loops f a source rfl).trans target)
  have reach :
      (filledBankCutGraph disc K loops f Kx).Reachable a v ↔
      (filledBankCutGraph disc K loops (Rev f) Ky).Reachable b (filledBankMate disc K loops f v) := by
    constructor
    · intro path
      have mapped : (filledBankCutGraph disc K loops (Rev f) Kx).Reachable (Φ a) (Φ v) :=
        ⟨path.some.map Φ.toHom⟩
      change (filledBankCutGraph disc K loops (Rev f) Kx).Reachable
        (filledBankMate disc K loops f a) (filledBankMate disc K loops f v) at mapped
      rwa [eqCut,atBase] at mapped
    · intro path
      have aligned : (filledBankCutGraph disc K loops (Rev f) Kx).Reachable (Φ a) (Φ v) := by
        change (filledBankCutGraph disc K loops (Rev f) Kx).Reachable
          (filledBankMate disc K loops f a) (filledBankMate disc K loops f v)
        rwa [eqCut,atBase]
      have mapped := (show (filledBankCutGraph disc K loops f Kx).Reachable (Φ.symm (Φ a)) (Φ.symm (Φ v))
        from ⟨aligned.some.map Φ.symm.toHom⟩)
      rwa [Φ.symm_apply_apply,Φ.symm_apply_apply] at mapped
  exact (developed_filled_boundary_is_cut_component disc K loops geometry embed P
    edges r k label N near paint j proper (fun {_ _}=>higher) (fun {_ _}=>matched) totalHigher left colourX v).symm.trans
    (reach.trans (developed_filled_boundary_is_cut_component disc K loops geometry embed P
      edges r k label N near paint j proper (fun {_ _}=>higher) (fun {_ _}=>matched) totalHigher right colourAtRev
      (filledBankMate disc K loops f v)))

end
end WellNestedWordProblem.Geometry.Walls.CubicalCenter

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.paired_developed_boundaries_are_opposite
