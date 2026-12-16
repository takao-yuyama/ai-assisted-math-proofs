import WellNestedWordProblem.CubicalGeometry.PairedDevelopedBoundaries
import WellNestedWordProblem.CubicalGeometry.ReferenceGermSets

/-! The reference set is determined by one crossing germ and
its descending type. The two descriptions at the same face,
whether on the same side or on opposite sides, agree. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.CubicalGeometry.SquarePaths WellNestedWordProblem.CubicalGeometry.WallColoring Relation SimpleGraph
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {G U Z : Type} [GroupLaw G] {seeds : List (Set G)}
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

def developedBankInSheet {B : Graded V} (P : PartialChamberSheets B U) (f : E) (x : V×U) : Set V :=
  {v | ∃ s : U, ReflTransGen P.liftedEdge x (v,s) ∧ filledBankCrossingMissing disc K loops P f (v,s)}

theorem developed_bank_in_sheet_subset {B : Graded V} (P : PartialChamberSheets B U)
    (f : E) (x : V×U) : developedBankInSheet disc K loops P f x⊆Bank f := by
  rintro _ ⟨s,_,missing⟩
  exact missing_filled_bank_crossing_is_in_bank disc K loops P missing

theorem filled_reference_germs_eq_at_opposite_face
    (geometry : FilledSquareGeometry disc K) (embed : CellsEmbedded seeds K)
    {B : Graded V} (P : PartialChamberSheets B U)
    (edges : B.edge=(H).Adj) (r k : ℕ) (label : W→Z) (N : Z→Finset Z)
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
    filledReferenceGerms disc K loops label N (k+1) (k+1) f (developedBankInSheet disc K loops P f x) (paint x)=
      filledReferenceGerms disc K loops label N (k+1) (k+1) (Rev f)
        (developedBankInSheet disc K loops P (Rev f) y) (paint y) := by
  let A := developedBankInSheet disc K loops P f x
  let C := developedBankInSheet disc K loops P (Rev f) y
  have paired (v : Bank f) : v.val∈A ↔ (filledBankMate disc K loops f v).val∈C :=
    paired_developed_boundaries_are_opposite disc K loops geometry embed P edges r k label N near
      paint j proper (fun {_ _}=>higher) (fun {_ _}=>matched) totalHigher source target left right colourX same v
  have imageEq : filledBankMateImage disc K loops f A=C := by
    ext v
    constructor
    · rintro ⟨z,here,rfl⟩
      exact (paired z).mp here
    · intro here
      let z : Bank (Rev f) := ⟨v,developed_bank_in_sheet_subset disc K loops P (Rev f) y here⟩
      obtain ⟨w,value⟩ := (filledBankMateEquiv disc K loops f).surjective z
      have read : (filledBankMate disc K loops f w).val=v := congrArg Subtype.val value
      exact ⟨w,(paired w).mpr (read.symm ▸ here),read⟩
  have sameRev : Same N (k+1) (paint x) (paint y) (label (Wall (Rev f))) := by
    rwa [filled_wall_of_reverse_germ]
  exact (filled_reference_germs_opposite_bank disc K loops label N (k+1) (k+1)
    (developed_bank_in_sheet_subset disc K loops P f x) imageEq (paint x)).trans
    (filled_reference_germs_same_type disc K loops label N (k+1) (k+1) rfl rfl sameRev)

theorem filled_reference_germs_eq_at_same_bank
    (geometry : FilledSquareGeometry disc K) (embed : CellsEmbedded seeds K)
    {B : Graded V} (P : PartialChamberSheets B U)
    (edges : B.edge=(H).Adj) (r k : ℕ) (label : W→Z) (N : Z→Finset Z)
    (near : ∀ a b,(filledWallProximity disc K loops r).Adj a b → label b∈N (label a))
    (paint : (V×U)→Z→Fin (k+1)) (j : Fin (k+1))
    (proper : ∀ x a b,b∈N a → paint x a≠paint x b)
    (higher : ∀ {x y},P.liftedEdge x y → ∀ e : E,Src e=x.1 → Dst e=y.1 → j<paint x (label (Wall e)))
    (matched : ∀ {x y},P.liftedEdge x y → ∀ e : E,Src e=x.1 → Dst e=y.1 →
      Same N (k+1) (paint x) (paint y) (label (Wall e)))
    (totalHigher : ∀ (x : V×U) (e : E),Src e=x.1 →
      j<paint x (label (Wall e)) → ∃ s : U,P.liftedEdge x (Dst e,s))
    {x y : V×U} {f : E} (aligned : x.1=y.1)
    (left : filledBankCrossingMissing disc K loops P f x)
    (right : filledBankCrossingMissing disc K loops P f y)
    (colourX : paint x (label (Wall f))=j)
    (same : Same N (k+1) (paint x) (paint y) (label (Wall f))) :
    filledReferenceGerms disc K loops label N (k+1) (k+1) f (developedBankInSheet disc K loops P f x) (paint x)=
      filledReferenceGerms disc K loops label N (k+1) (k+1) f (developedBankInSheet disc K loops P f y) (paint y) := by
  let A := developedBankInSheet disc K loops P f x
  let C := developedBankInSheet disc K loops P f y
  have colourY := (same.color N).symm.trans colourX
  have eq :
      filledBankCutGraph disc K loops f (fun w=>j<paint x (label w))=
        filledBankCutGraph disc K loops f (fun w=>j<paint y (label w)) := by
    simpa only [colourX,colourY] using filled_bank_cut_graph_eq_of_boundary_type disc K loops label N r k near
      f (paint x) (paint y) (proper x) (proper y) same
  have start : (⟨x.1,missing_filled_bank_crossing_is_in_bank disc K loops P left⟩ : Bank f)=
      ⟨y.1,missing_filled_bank_crossing_is_in_bank disc K loops P right⟩ := Subtype.ext aligned
  have agree (v : Bank f) : v.val∈A ↔ v.val∈C := by
    have a := developed_filled_boundary_is_cut_component disc K loops geometry embed P edges r k label N near
      paint j proper (fun {_ _}=>higher) (fun {_ _}=>matched) totalHigher left colourX v
    have b := developed_filled_boundary_is_cut_component disc K loops geometry embed P edges r k label N near
      paint j proper (fun {_ _}=>higher) (fun {_ _}=>matched) totalHigher right colourY v
    change (filledBankCutGraph disc K loops f (fun w=>j<paint x (label w))).Reachable _ _ ↔
      v.val∈A at a
    change (filledBankCutGraph disc K loops f (fun w=>j<paint y (label w))).Reachable _ _ ↔
      v.val∈C at b
    rw [eq,start] at a
    exact a.symm.trans b
  have equal : A=C := Set.ext (fun v=>⟨fun hv=>
    (agree ⟨v,developed_bank_in_sheet_subset disc K loops P f x hv⟩).mp hv,fun hv=>
    (agree ⟨v,developed_bank_in_sheet_subset disc K loops P f y hv⟩).mpr hv⟩)
  exact filled_reference_germs_same_type disc K loops label N (k+1) (k+1) rfl equal same

end
end WellNestedWordProblem.Geometry.Walls.CubicalCenter

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.filled_reference_germs_eq_at_opposite_face
#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.filled_reference_germs_eq_at_same_bank
