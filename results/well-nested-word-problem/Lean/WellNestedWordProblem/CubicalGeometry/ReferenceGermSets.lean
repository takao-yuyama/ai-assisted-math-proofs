import WellNestedWordProblem.CubicalGeometry.ColoredGermTokens
import WellNestedWordProblem.CubicalGeometry.OppositeFilledBanks
import WellNestedWordProblem.CubicalGeometry.FilledCoorientations

/-! A reference boundary is represented by the labelled crossing
germs of both coorientations. This representation is unchanged
when a cut component is described from the opposite bank. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.CubicalGeometry.WallColoring
open scoped Pointwise
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {G Z : Type} [GroupLaw G] {seeds : List (Set G)}
variable (disc : Discrete seeds) (K : Subgroup G) (loops : CubicalOrbitLoops seeds disc K)

local notation "V" => (FilledOrbitVertex disc K)
local notation "E" => (FilledOrbitGerm disc K)
local notation "W" => (FilledWall disc K loops)
local notation "Wall" => (filledWallOfGerm disc K loops)
local notation "Src" => (filledGermSource disc K)
local notation "Dst" => (filledGermTarget disc K)
local notation "Side" => (filledDirectedSide disc K loops)
local notation "Bank" => (filledWallBank disc K loops)
local notation "Rev" => (reverseFilledGerm disc K)

def filledGermColorLabel (label : W→Z) (e : E) : Z := label (Wall e)

def filledReferenceGerms (label : W→Z) (N : Z→Finset Z) (k n : ℕ) (f : E) (A : Set V) (c : Z→Fin n) :
    Set (CubicalGeometry.WallColoring.ColoredGerm (filledGermColorLabel disc K loops label) N k n) :=
  {t | ∃ e : E,Src e∈A ∧ Side e=Side f ∧
    (t=CubicalGeometry.WallColoring.coloredGerm (filledGermColorLabel disc K loops label) N k n e c ∨
      t=CubicalGeometry.WallColoring.coloredGerm (filledGermColorLabel disc K loops label) N k n (Rev e) c)}

private theorem filled_same_side_same_wall {e f : E} (eq : Side e=Side f) :
    Wall e=Wall f := Quotient.sound (Or.inl (Subtype.ext eq))

theorem filled_reference_germs_same_type (label : W→Z) (N : Z→Finset Z) (k n : ℕ) {f h : E} {A B : Set V} {c d : Z→Fin n}
    (read : Side f=Side h) (support : A=B) (same : Same N k c d (label (Wall f))) :
    filledReferenceGerms disc K loops label N k n f A c=filledReferenceGerms disc K loops label N k n h B d := by
  have agrees (e : E) (edge : Side e=Side f) :
      CubicalGeometry.WallColoring.coloredGerm (filledGermColorLabel disc K loops label) N k n e c=
        CubicalGeometry.WallColoring.coloredGerm (filledGermColorLabel disc K loops label) N k n e d := by
    apply (CubicalGeometry.WallColoring.colored_germ_eq _ _ _ _).mpr
    refine ⟨rfl,?_⟩
    change Same N k c d (label (Wall e))
    rw [filled_same_side_same_wall disc K loops edge]
    exact same
  have reverse_agrees (e : E) (edge : Side e=Side f) :
      CubicalGeometry.WallColoring.coloredGerm (filledGermColorLabel disc K loops label) N k n (Rev e) c=
        CubicalGeometry.WallColoring.coloredGerm (filledGermColorLabel disc K loops label) N k n (Rev e) d := by
    apply (CubicalGeometry.WallColoring.colored_germ_eq _ _ _ _).mpr
    refine ⟨rfl,?_⟩
    change Same N k c d (label (Wall (Rev e)))
    rw [filled_wall_of_reverse_germ,filled_same_side_same_wall disc K loops edge]
    exact same
  ext t
  constructor
  · rintro ⟨e,inside,edge,align|align⟩
    · exact ⟨e,support ▸ inside,edge.trans read,.inl (align.trans (agrees e edge))⟩
    · exact ⟨e,support ▸ inside,edge.trans read,.inr (align.trans (reverse_agrees e edge))⟩
  · rintro ⟨e,inside,edge,align|align⟩
    · have back := edge.trans read.symm
      exact ⟨e,support.symm ▸ inside,back,.inl (align.trans (agrees e back).symm)⟩
    · have back := edge.trans read.symm
      exact ⟨e,support.symm ▸ inside,back,.inr (align.trans (reverse_agrees e back).symm)⟩

def filledBankMateImage (f : E) (A : Set V) : Set V :=
  {y | ∃ x : Bank f,x.val∈A ∧ (filledBankMate disc K loops f x).val=y}

theorem filled_reference_germs_opposite_bank (label : W→Z) (N : Z→Finset Z) (k n : ℕ)
    {f : E} {A B : Set V} (inL : A⊆Bank f)
    (across : filledBankMateImage disc K loops f A=B) (c : Z→Fin n) :
    filledReferenceGerms disc K loops label N k n f A c=
      filledReferenceGerms disc K loops label N k n (Rev f) B c := by
  have reverseFrom {e h : E} (eq : Side e=Side h) : Side (Rev e)=Side (Rev h) := by
    rw [filled_reverse_directed_side,filled_reverse_directed_side,eq]
  have refl : ∀ e : E,Rev (Rev e)=e := filled_germ_reverse_involutive disc K
  ext t
  constructor
  · rintro ⟨e,inside,edge,h⟩
    let x : Bank f := ⟨Src e,inL inside⟩
    have goes : Dst e∈B := across ▸ ⟨x,inside,filled_bank_mate_of_crossing disc K loops f x rfl edge⟩
    refine ⟨Rev e,(filled_germ_reverse_source disc K e).symm ▸ goes,reverseFrom edge,?_⟩
    exact h.elim (fun u=>.inr (by rwa [refl])) (fun u=>.inl u)
  · rintro ⟨e,inside,edge,h⟩
    obtain ⟨x,atX,matching⟩ := across.symm ▸ inside
    have back : Side (Rev e)=Side f := by simpa only [refl] using reverseFrom edge
    have atMate : Src e=(filledBankMate disc K loops f x).val := matching.symm
    have target : Dst e=x.val := by
      let y := filledBankMate disc K loops f x
      have read := filled_bank_mate_of_crossing disc K loops (Rev f) y atMate edge
      exact read.symm.trans (filled_bank_mate_back disc K loops f x)
    have goes : Src (Rev e)∈A := ((filled_germ_reverse_source disc K e).trans target).symm ▸ atX
    exact ⟨Rev e,goes,back,h.elim (fun u=>.inr (by rwa [refl])) (fun u=>.inl u)⟩

end
end WellNestedWordProblem.Geometry.Walls.CubicalCenter

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.filled_reference_germs_opposite_bank
