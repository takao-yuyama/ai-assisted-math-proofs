import WellNestedWordProblem.CubicalGeometry.FilledBankCutGraph
import WellNestedWordProblem.CubicalGeometry.PartialBoundaryHalfspaces

/-! The two banks of a filled wall are joined by unique crossing
edges. Square transport identifies their cut graphs, preserving
the label of every tangent wall. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter

open MullerSchupp.GroupComparisons (GroupLaw)
open scoped Pointwise
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {G : Type} [GroupLaw G] {seeds : List (Set G)}
variable (disc : Discrete seeds) (K : Subgroup G) (loops : CubicalOrbitLoops seeds disc K)

local notation "V" => (FilledOrbitVertex disc K)
local notation "E" => (FilledOrbitGerm disc K)
local notation "H" => (filledOrbitGraph disc K loops)
local notation "Src" => (filledGermSource disc K)
local notation "Dst" => (filledGermTarget disc K)
local notation "Rev" => (reverseFilledGerm disc K)
local notation "Side" => (filledDirectedSide disc K loops)
local notation "Bank" => (filledWallBank disc K loops)
local notation "Wall" => (filledWallOfGerm disc K loops)

private theorem crossing_target_in_opposite_bank {e f : E} (same : Side e=Side f) :
    Dst e∈Bank (Rev f) := by
  refine ⟨Rev e,filled_germ_reverse_source disc K e,?_⟩
  rw [filled_reverse_directed_side,filled_reverse_directed_side,same]

def filledBankMate (f : E) (x : Bank f) : Bank (Rev f) :=
  ⟨Dst x.property.choose,crossing_target_in_opposite_bank disc K loops x.property.choose_spec.2⟩

theorem filled_bank_mate_of_crossing (f : E) (x : Bank f) {e : E}
    (source : Src e=x.val) (side : Side e=Side f) :
    (filledBankMate disc K loops f x).val=Dst e :=
  filled_crossing_target_unique disc K loops (x.property.choose_spec.1.trans source.symm)
    (x.property.choose_spec.2.trans side.symm)

theorem filled_bank_mate_has_crossing (f : E) (x : Bank f) :
    ∃ e : E,Src e=x.val ∧ Dst e=(filledBankMate disc K loops f x).val ∧ Side e=Side f :=
  ⟨x.property.choose,x.property.choose_spec.1,rfl,x.property.choose_spec.2⟩

private def inverseBankMate (f : E) (y : Bank (Rev f)) : Bank f :=
  ⟨Dst y.property.choose,by
    refine ⟨Rev y.property.choose,filled_germ_reverse_source disc K y.property.choose,?_⟩
    rw [filled_reverse_directed_side,y.property.choose_spec.2,filled_reverse_directed_side,
      compl_compl]⟩

def filledBankMateEquiv (f : E) : Bank f ≃ Bank (Rev f) where
  toFun := filledBankMate disc K loops f
  invFun := inverseBankMate disc K loops f
  left_inv x := by
    obtain ⟨e,source,target,side⟩ := filled_bank_mate_has_crossing disc K loops f x
    let y := filledBankMate disc K loops f x
    have diff : Side (Rev e)=Side (Rev f) := by rw [filled_reverse_directed_side,filled_reverse_directed_side,side]
    have holds : Src (Rev e)=y.val := (filled_germ_reverse_source disc K e).trans target
    refine Subtype.ext ((filled_crossing_target_unique disc K loops
      (y.property.choose_spec.1.trans holds.symm) (y.property.choose_spec.2.trans diff.symm)).trans ?_)
    exact (filled_germ_reverse_target disc K e).trans source
  right_inv y := by
    let e := y.property.choose
    have read := y.property.choose_spec
    have source : Src (Rev e)=(inverseBankMate disc K loops f y).val := filled_germ_reverse_source disc K e
    have side : Side (Rev e)=Side f := by
      rw [filled_reverse_directed_side,show Side e=Side (Rev f) from read.2,filled_reverse_directed_side,
        compl_compl]
    exact Subtype.ext ((filled_bank_mate_of_crossing disc K loops f _ source side).trans
      ((filled_germ_reverse_target disc K e).trans read.1))

variable (geometry : FilledSquareGeometry disc K) (embed : CellsEmbedded seeds K)

include geometry embed in
theorem filled_bank_mates_complete_square (f : E) {x y : Bank f} {e : E}
    (source : Src e=x.val) (target : Dst e=y.val) :
    ∃ a b e' : E,FilledSquare disc K a e' e b ∧
      Src a=x.val ∧ Src b=y.val ∧ Dst a=(filledBankMate disc K loops f x).val ∧
      Dst b=(filledBankMate disc K loops f y).val ∧ Side a=Side f ∧ Side b=Side f ∧ Wall e'=Wall e := by
  obtain ⟨a,ax,am,fa⟩ := filled_bank_mate_has_crossing disc K loops f x
  obtain ⟨b,by_,bm,fb⟩ := filled_bank_mate_has_crossing disc K loops f y
  have left : Src a∈Side b := (fa.trans fb.symm) ▸ filled_directed_side_has_source disc K loops a
  have right : Dst a∉Side b := (fa.trans fb.symm) ▸ filled_directed_side_excludes_target disc K loops a
  have distance : (H).dist (Src b) (Src a)=1 := by
    rw [by_,ax,←source,←target]
    have crossing : (H).Adj (Src e) (Dst e) := filled_germ_is_adjacent disc K e
    exact SimpleGraph.dist_eq_one_iff_adj.mpr crossing.symm
  have lengths := filled_crossing_edge_lengths disc K loops left right
  have downA : filledDepth disc K geometry embed loops (Dst b) (Dst a)+1 =
      filledDepth disc K geometry embed loops (Dst b) (Src a) := by
    rw [filled_depth_eq_distance,filled_depth_eq_distance,lengths.1,lengths.2.1]
  have downE : filledDepth disc K geometry embed loops (Dst b) (Dst e)+1 =
      filledDepth disc K geometry embed loops (Dst b) (Src a) := by
    have adj : (H).Adj (Src b) (Dst b) := filled_germ_is_adjacent disc K b
    have one := SimpleGraph.dist_eq_one_iff_adj.mpr adj.symm
    rw [filled_depth_eq_distance,filled_depth_eq_distance,target,←by_,lengths.2.1,distance,one]
  have apart : Dst a≠Dst e := by
    intro equal
    exact right (equal ▸ (target.trans by_.symm).symm ▸ filled_directed_side_has_source disc K loops b)
  obtain ⟨e',b',sq,_⟩ := filled_germs_have_descending_square disc K geometry embed loops (Dst b)
    (ax.trans source.symm) apart downA downE
  have points := filled_square_source_tip_agreement disc K sq
  have bankSide : Side b'=Side f :=
    (filled_directed_side_of_opposite_edge disc K loops geometry embed sq).symm.trans fa
  have src : Src b'=y.val := points.2.2.2.symm.trans target
  have tip := filled_bank_mate_of_crossing disc K loops f y src bankSide
  have same : Wall e'=Wall e := Quotient.sound (Or.inl (Subtype.ext
    (filled_directed_side_of_opposite_edge disc K loops geometry embed
      (filled_square_swap_paths disc K sq)).symm))
  exact ⟨a,b',e',sq,ax,src,am,tip.symm,fa,bankSide,same⟩

theorem filled_bank_mate_back (f : E) (x : Bank f) :
    (filledBankMate disc K loops (Rev f) (filledBankMate disc K loops f x)).val=x.val := by
  obtain ⟨e,source,target,side⟩ := filled_bank_mate_has_crossing disc K loops f x
  have back : Src (Rev e)=(filledBankMate disc K loops f x).val :=
    (filled_germ_reverse_source disc K e).trans target
  have onSide : Side (Rev e)=Side (Rev f) := by
    rw [filled_reverse_directed_side,filled_reverse_directed_side,side]
  exact (filled_bank_mate_of_crossing disc K loops _ _ back onSide).trans
    ((filled_germ_reverse_target disc K e).trans source)

def filledBankCutMateIso (f : E) (keep : FilledWall disc K loops→Prop) :
    filledBankCutGraph disc K loops f keep ≃g filledBankCutGraph disc K loops (Rev f) keep where
  toEquiv := filledBankMateEquiv disc K loops f
  map_rel_iff' := by
    intro x y
    let mx := filledBankMate disc K loops f x
    let my := filledBankMate disc K loops f y
    change (filledBankCutGraph disc K loops (Rev f) keep).Adj mx my ↔
      (filledBankCutGraph disc K loops f keep).Adj x y
    constructor
    · rintro ⟨e,s,t,he⟩
      obtain ⟨a,b,e',sq,_,_,xa,yb,_,_,same⟩ :=
        filled_bank_mates_complete_square disc K loops geometry embed (Rev f) s t
      have points := filled_square_source_tip_agreement disc K sq
      exact ⟨e',points.2.2.1.symm.trans (xa.trans (filled_bank_mate_back disc K loops f x)),
        points.2.1.trans (yb.trans (filled_bank_mate_back disc K loops f y)),same.symm ▸ he⟩
    · rintro ⟨e,s,t,he⟩
      obtain ⟨a,b,e',sq,_,_,xa,yb,_,_,same⟩ :=
        filled_bank_mates_complete_square disc K loops geometry embed f s t
      have points := filled_square_source_tip_agreement disc K sq
      exact ⟨e',points.2.2.1.symm.trans xa,points.2.1.trans yb,same.symm ▸ he⟩

variable [K.Normal]
local instance instMulActionQuotientSubgroupFilledOrbitVertex_wNCubeOppositeFilledBanks : MulAction (G⧸K) V := filledOrbitGroupAction disc K
local instance instMulActionQuotientSubgroupFilledOrbitGerm_wNCubeOppositeFilledBanks : MulAction (G⧸K) E := filledGermGroupAction disc K

theorem filled_bank_mate_moves (g : G⧸K) (f : E) (x : Bank f) (y : Bank (g • f))
    (read : y.val=g • x.val) :
    (filledBankMate disc K loops (g • f) y).val=g • (filledBankMate disc K loops f x).val := by
  obtain ⟨e,source,target,side⟩ := filled_bank_mate_has_crossing disc K loops f x
  have sent : Src (g • e)=y.val := by rw [filled_germ_source_moves,source,read]
  have toward : Side (g • e)=Side (g • f) := by
    rw [filled_directed_side_moves,filled_directed_side_moves,side]
  rw [filled_bank_mate_of_crossing disc K loops _ _ sent toward,filled_germ_target_moves,target]

end
end WellNestedWordProblem.Geometry.Walls.CubicalCenter

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.filled_bank_mates_complete_square

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.filledBankCutMateIso
