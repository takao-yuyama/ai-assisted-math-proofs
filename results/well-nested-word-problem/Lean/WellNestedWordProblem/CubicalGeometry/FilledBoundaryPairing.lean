import WellNestedWordProblem.CubicalGeometry.GlobalBoundaryPairing
import WellNestedWordProblem.CubicalGeometry.BalancedBoundaryReferences

/-! On the actual boundary fibre the two abstract sides are
exactly the two coorientations of the same physical wall. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.CubicalGeometry.SquarePaths WellNestedWordProblem.CubicalGeometry.WallColoring WellNestedWordProblem.CubicalGeometry.Gluing
open scoped Pointwise
attribute [local instance] Electric.Combing.toGroup
set_option maxHeartbeats 2500000
noncomputable section

variable {G U Z : Type} [GroupLaw G] {seeds : List (Set G)}
variable (disc : Discrete seeds) (K : Subgroup G) (loops : CubicalOrbitLoops seeds disc K)

local notation "Q" => (G⧸K)
local notation "V" => (FilledOrbitVertex disc K)
local notation "E" => (FilledOrbitGerm disc K)
local notation "O" => (FilledOrientedWall disc K loops)
local notation "W" => (FilledWall disc K loops)
local notation "Oriented" => (orientedWallOfFilledGerm disc K loops)
local notation "Rev" => (reverseFilledGerm disc K)
local notation "Other" => (filledWallComplement disc K loops)

theorem filled_reference_has_two_sides {B : Graded V} (P : PartialChamberSheets B U)
    (label : W→Z) (N : Z→Finset Z) (k : ℕ) (paint : (V×U)→Z→Fin (k+1)) (j : Fin (k+1))
    (p : FilledColorPanel disc K loops P label paint j) (b : FilledColorBoundary disc K loops P label paint j) (faces : filledBoundaryReference disc K loops P label N k paint j b=filledPanelReference disc K loops P label N k paint j p) :
    b.val.2=Oriented p.val.1 ∨ b.val.2=Oriented (Rev p.val.1) := by
  have has := (filled_panel_reference_contains_germ disc K loops P label N paint j p).1
  have there : CubicalGeometry.WallColoring.coloredGerm (filledGermColorLabel disc K loops label) N (k+1) (k+1) p.val.1 (paint p.val.2)∈
      filledBoundaryReference disc K loops P label N k paint j b := by rwa [faces]
  obtain ⟨d,_,orient,_⟩ := filled_reference_germ_has_anchor disc K loops P label N k paint j b p.val.1 (paint p.val.2) there
  cases d
  · exact .inl orient
  · exact .inr orient

def filledReferenceCoorientation {B : Graded V} (P : PartialChamberSheets B U)
    (label : W→Z) (N : Z→Finset Z) (k : ℕ) (paint : (V×U)→Z→Fin (k+1)) (j : Fin (k+1))
    (R : Set (CubicalGeometry.WallColoring.ColoredGerm (filledGermColorLabel disc K loops label) N (k+1) (k+1))) : Option O := by
  classical
  exact if h : ∃ p : FilledColorPanel disc K loops P label paint j,filledPanelReference disc K loops P label N k paint j p=R then some (Oriented h.choose.val.1) else none

def filledBoundarySide {B : Graded V} (P : PartialChamberSheets B U)
    (label : W→Z) (N : Z→Finset Z) (k : ℕ) (paint : (V×U)→Z→Fin (k+1)) (j : Fin (k+1))
    (b : FilledColorBoundary disc K loops P label paint j) : Bool := by
  classical
  exact if filledReferenceCoorientation disc K loops P label N k paint j (filledBoundaryReference disc K loops P label N k paint j b)=some b.val.2 then false else true

theorem filled_boundary_side_eq_iff {B : Graded V} (P : PartialChamberSheets B U)
    (label : W→Z) (N : Z→Finset Z) (k : ℕ) (paint : (V×U)→Z→Fin (k+1)) (j : Fin (k+1))
    (a b : FilledColorBoundary disc K loops P label paint j) (faces : filledBoundaryReference disc K loops P label N k paint j a=filledBoundaryReference disc K loops P label N k paint j b) :
    filledBoundarySide disc K loops P label N k paint j a=filledBoundarySide disc K loops P label N k paint j b ↔
      a.val.2=b.val.2 := by
  classical
  let R := filledBoundaryReference disc K loops P label N k paint j a
  have atR : ∃ p : FilledColorPanel disc K loops P label paint j,filledPanelReference disc K loops P label N k paint j p=R := ⟨a.property.choose,rfl⟩
  let p := atR.choose
  have read : filledReferenceCoorientation disc K loops P label N k paint j R=some (Oriented p.val.1) :=
    dite_eq_left atR
  have here : filledPanelReference disc K loops P label N k paint j p=R := atR.choose_spec
  have aSides := filled_reference_has_two_sides disc K loops P label N k paint j p a here.symm
  have bSides := filled_reference_has_two_sides disc K loops P label N k paint j p b (faces.symm.trans here.symm)
  have different : Oriented (Rev p.val.1)≠Oriented p.val.1 := by
    rw [←filled_wall_complement_of_germ]
    exact filled_wall_complement_ne disc K loops _
  unfold filledBoundarySide
  rw [←faces,show filledBoundaryReference disc K loops P label N k paint j a=R from rfl,read]
  rcases aSides with left|left <;> rcases bSides with right|right <;>
    simp [left,right,different,Ne.symm different]

theorem filled_boundary_side_counts [Finite U] {B : Graded V} (P : PartialChamberSheets B U)
    (label : W→Z) (N : Z→Finset Z) (k : ℕ) (paint : (V×U)→Z→Fin (k+1)) (j : Fin (k+1))
    (S : FilledColorCut disc K loops P label N k paint j)
    (balance : FilledFaceCounts disc K loops label N (k+1) (k+1) paint) (R : Set (CubicalGeometry.WallColoring.ColoredGerm (filledGermColorLabel disc K loops label) N (k+1) (k+1))) :
    Nat.card {b : {b : FilledColorBoundary disc K loops P label paint j // filledBoundaryReference disc K loops P label N k paint j b=R} // filledBoundarySide disc K loops P label N k paint j b.val=false} =
      Nat.card {b : {b : FilledColorBoundary disc K loops P label paint j // filledBoundaryReference disc K loops P label N k paint j b=R} // filledBoundarySide disc K loops P label N k paint j b.val=true} := by
  classical
  let F := {b : FilledColorBoundary disc K loops P label paint j // filledBoundaryReference disc K loops P label N k paint j b=R}
  let bit := filledBoundarySide disc K loops P label N k paint j
  by_cases has : ∃ p : FilledColorPanel disc K loops P label paint j,filledPanelReference disc K loops P label N k paint j p=R
  · let p := has.choose
    have read : filledReferenceCoorientation disc K loops P label N k paint j R=some (Oriented p.val.1) :=
      dite_eq_left has
    have atR : filledPanelReference disc K loops P label N k paint j p=R := has.choose_spec
    let side (t : Bool) := if t then Oriented (Rev p.val.1) else Oriented p.val.1
    have diff : Oriented (Rev p.val.1)≠Oriented p.val.1 := by
      rw [←filled_wall_complement_of_germ]
      exact filled_wall_complement_ne disc K loops _
    have choice (b : F) (t : Bool) : bit b.val=t ↔ b.val.val.2=side t := by
      have sides := filled_reference_has_two_sides disc K loops P label N k paint j p b.val
        (b.property.trans atR.symm)
      change (if filledReferenceCoorientation disc K loops P label N k paint j (filledBoundaryReference disc K loops P label N k paint j b.val)=some b.val.val.2
        then false else true)=t ↔ b.val.val.2=side t
      rw [b.property,read]
      cases t <;> rcases sides with h|h <;> simp [h,diff,Ne.symm diff,side]
    let e (t : Bool) : {b : F // bit b.val=t} ≃
        {b : FilledColorBoundary disc K loops P label paint j //
          filledBoundaryReference disc K loops P label N k paint j b=R ∧ b.val.2=side t} :=
      { toFun := fun b=>⟨b.val.val,b.val.property,(choice b.val t).mp b.property⟩
        invFun := fun b=>⟨⟨b.val,b.property.1⟩,(choice ⟨b.val,b.property.1⟩ t).mpr b.property.2⟩
        left_inv _ := rfl
        right_inv _ := rfl }
    change Nat.card {b : F // bit b.val=false}=Nat.card {b : F // bit b.val=true}
    rw [Nat.card_congr (e false),Nat.card_congr (e true),←atR]
    exact filled_reference_two_sides_balanced disc K loops S balance p
  · have _ : IsEmpty F := ⟨fun x=>has ⟨x.val.property.choose,x.property⟩⟩
    change Nat.card {b : F // bit b.val=false}=Nat.card {b : F // bit b.val=true}
    simp

theorem filled_reference_sides_are_opposite {B : Graded V} (P : PartialChamberSheets B U)
    (label : W→Z) (N : Z→Finset Z) (k : ℕ) (paint : (V×U)→Z→Fin (k+1)) (j : Fin (k+1))
    (a b : FilledColorBoundary disc K loops P label paint j) (faces : filledBoundaryReference disc K loops P label N k paint j a=filledBoundaryReference disc K loops P label N k paint j b) (opposed : a.val.2≠b.val.2) :
    a.val.2=Other b.val.2 := by
  let p := b.property.choose
  have atP : filledBoundaryReference disc K loops P label N k paint j b=filledPanelReference disc K loops P label N k paint j p := rfl
  have right : b.val.2=Oriented p.val.1 := (congrArg Prod.snd b.property.choose_spec).symm
  rcases filled_reference_has_two_sides disc K loops P label N k paint j p a (faces.trans atP) with same|other
  · exact (opposed (same.trans right.symm)).elim
  · rw [right,filled_wall_complement_of_germ]
    exact other


variable [K.Normal]
local instance instMulActionQuotientSubgroupElemSetFilledOrbitVertexFilledOrientedWall_wNCubeFilledBoundaryPairing : MulAction Q O := filledOrientedWallAction disc K loops

theorem pair_filled_boundaries [Finite U] {B : Graded V} {k : ℕ}
    (P : PartialChamberSheets B U) (label : W→Z) (N : Z→Finset Z)
    (paint : (V×U)→Z→Fin (k+1)) (j : Fin (k+1))
    (S : FilledColorCut disc K loops P label N k paint j) (D : FilledPanelDynamics disc K loops P label paint)
    (balance : FilledFaceCounts disc K loops label N (k+1) (k+1) paint)
    [MulAction Q (CubicalGeometry.WallColoring.ColoredGerm (filledGermColorLabel disc K loops label) N (k+1) (k+1))] :
    letI := filledColorBoundaryAction disc K loops P label paint j D
    let X := FilledColorBoundary disc K loops P label paint j
    let ref := filledBoundaryReference disc K loops P label N k paint j
    (∀ (g : Q) (b : X),ref (g • b)=g • ref b) →
    (∀ R : Set (CubicalGeometry.WallColoring.ColoredGerm (filledGermColorLabel disc K loops label) N (k+1) (k+1)),∃ J : FiniteIndexNormalSubgroup (MulAction.stabilizer Q R),
      ∀ (g : MulAction.stabilizer Q R) (b : X),ref b=R → (g.val • b=b ↔ g∈J.toSubgroup)) →
    ∃ join : X×Bool→X×Bool,Function.Involutive join ∧
      (∀ p,ref (join p).1=ref p.1) ∧
      (∀ (g : Q) x b,join (g • x,b)=(g • (join (x,b)).1,(join (x,b)).2)) ∧
      (∀ p,(join p).1.val.2=Other p.1.val.2) ∧ ∀ p,(join p).2= !p.2 := by
  classical
  let _ := filledColorBoundaryAction disc K loops P label paint j D
  intro X ref natural kernels
  let side := filledBoundarySide disc K loops P label N k paint j
  have finite (R : Set (CubicalGeometry.WallColoring.ColoredGerm (filledGermColorLabel disc K loops label) N (k+1) (k+1))) : Finite {b : X // ref b=R} := by
    by_cases occupied : R.Nonempty
    · exact filled_reference_has_finite_boundary_fiber disc K loops P label N k paint j occupied
    · let _ : IsEmpty {b : X // ref b=R} := ⟨fun b=>occupied (b.property ▸
        ⟨_,(filled_panel_reference_contains_germ disc K loops P label N paint j b.val.property.choose).1⟩)⟩
      infer_instance
  have moves (g : Q) (a b : X) (same : ref a=ref b) :
      side (g • a)=side (g • b) ↔ side a=side b := by
    have next : ref (g • a)=ref (g • b) := by rw [natural,natural,same]
    rw [filled_boundary_side_eq_iff disc K loops P label N k paint j _ _ next,
      filled_boundary_side_eq_iff disc K loops P label N k paint j a b same]
    change g • a.val.2=g • b.val.2 ↔ a.val.2=b.val.2
    exact (MulAction.injective g).eq_iff
  choose J works using kernels
  obtain ⟨join,invol,faces,act,opposed,bits⟩ := CubicalGeometry.Gluing.pair_regular_boundary_fibers ref natural finite side moves
    (filled_boundary_side_counts disc K loops P label N k paint j S balance) J works
  refine ⟨join,invol,faces,act,fun p=>?_,bits⟩
  apply filled_reference_sides_are_opposite disc K loops P label N k paint j _ _ (faces p)
  exact fun eq=>opposed p ((filled_boundary_side_eq_iff disc K loops P label N k paint j _ _ (faces p)).mpr eq)

end
end WellNestedWordProblem.Geometry.Walls.CubicalCenter

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.pair_filled_boundaries
