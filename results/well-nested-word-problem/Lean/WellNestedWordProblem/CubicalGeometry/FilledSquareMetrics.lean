import WellNestedWordProblem.CubicalGeometry.FilledGrading

/-! Every four-cycle is a genuine square. Opposite edges of a
square give the same oriented distance comparison at every
root, the first step toward the wallspace of the filled orbit. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter

open MullerSchupp.GroupComparisons (GroupLaw)
open SimpleGraph WellNestedWordProblem.Geometry.Walls.CubicalCenter.FilledBall
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {G : Type} [GroupLaw G] {seeds : List (Set G)} (disc : Discrete seeds) (K : Subgroup G)
variable (geometry : FilledSquareGeometry disc K) (embed : CellsEmbedded seeds K)
variable (loops : CubicalOrbitLoops seeds disc K)

local notation "H" => (filledOrbitGraph disc K loops)
local notation "Src" => (filledGermSource disc K)
local notation "Dst" => (filledGermTarget disc K)
local notation "Rev" => (reverseFilledGerm disc K)
local notation "D" => (filledDepth disc K geometry embed loops)

include geometry embed loops in
theorem filled_germs_same_endpoints {e f : FilledOrbitGerm disc K}
    (src : Src e=Src f) (dst : Dst e=Dst f) : e=f := by
  let o := Src e
  let C := developedEquiv disc K geometry embed o loops
  let x := C.symm o
  let y := C.symm (Dst e)
  have atX : developedImage disc K geometry embed o x=o := C.apply_symm_apply _
  obtain ⟨u,xe⟩ := developed_outgoing_exists disc K geometry embed o x e atX.symm
  obtain ⟨v,xf⟩ := developed_outgoing_exists disc K geometry embed o x f (src.symm.trans atX.symm)
  have eq : u=v := C.injective ((developed_edge_target disc K geometry embed o xe).trans
    (dst.trans (developed_edge_target disc K geometry embed o xf).symm))
  exact developed_edge_unique_label disc K geometry embed o xe (eq.symm ▸ xf)

include geometry embed loops in
theorem filled_four_cycle_is_square {e f g h : FilledOrbitGerm disc K}
    (source : Src e=Src g) (tip : Dst f=Dst h) (toF : Dst e=Src f) (toH : Dst g=Src h)
    (different : Dst e≠Dst g) (away : Src e≠Dst f) : FilledSquare disc K e f g h := by
  let o := Src e
  have base : D o o=0 := filled_depth_at_root disc K geometry embed loops o
  have leE : D o (Dst e)=1 := by
    have eq := filled_germ_level_change disc K geometry embed loops o e
    change D o (Src e)=0 at base
    omega
  have leG : D o (Dst g)=1 := by
    have eq := filled_germ_level_change disc K geometry embed loops o g
    rw [←source,show D o (Src e)=0 from base] at eq
    omega
  have leF : D o (Dst f)=2 := by
    have eq := filled_germ_level_change disc K geometry embed loops o f
    rw [←toF,leE] at eq
    rcases eq with top|zero
    · exact top.symm
    · exact (away (filled_depth_zero disc K geometry embed loops o (by omega)).symm).elim
  have sqSrc : Src (Rev f)=Src (Rev h) := by
    simpa only [filled_germ_reverse_source] using tip
  have sqTips : Dst (Rev f)≠Dst (Rev h) := by
    simpa only [filled_germ_reverse_target,←toF,←toH] using different
  have downF : D o (Dst (Rev f))+1=D o (Src (Rev f)) := by
    simp only [filled_germ_reverse_target,filled_germ_reverse_source,←toF,leE,leF]
  have downH : D o (Dst (Rev h))+1=D o (Src (Rev f)) := by
    simp only [filled_germ_reverse_target,filled_germ_reverse_source,←toH,leG,leF]
  obtain ⟨p,q,square,lower⟩ := filled_germs_have_descending_square disc K geometry embed loops o
    sqSrc sqTips downF downH
  have ends := filled_square_source_tip_agreement disc K square
  have depthZero : D o (Dst p)=0 := by
    rw [filled_germ_reverse_target,←toF,leE] at lower
    omega
  have home : Dst p=o := filled_depth_zero disc K geometry embed loops o depthZero
  have eCheck : Rev p=e := by
    apply filled_germs_same_endpoints disc K geometry embed loops
    · rw [filled_germ_reverse_source]
      exact home
    · rw [filled_germ_reverse_target,←ends.2.2.1,filled_germ_reverse_target,←toF]
  have gCheck : Rev q=g := by
    apply filled_germs_same_endpoints disc K geometry embed loops
    · rw [filled_germ_reverse_source,←ends.2.1,home]
      exact source
    · rw [filled_germ_reverse_target,←ends.2.2.2,filled_germ_reverse_target,←toH]
  have back := FilledBall.reverse_two_opposite_paths square
  simpa only [filled_germ_reverse_reverse,eCheck,gCheck] using back

include geometry embed loops in
theorem filled_square_opposite_edge_distance_comparison (o : FilledOrbitVertex disc K)
    {e f g h : FilledOrbitGerm disc K} (square : FilledSquare disc K e f g h) :
    (H).dist o (Src e)<(H).dist o (Dst e) ↔ (H).dist o (Src h)<(H).dist o (Dst h) := by
  have forward {e f g h : FilledOrbitGerm disc K} (s : FilledSquare disc K e f g h)
      (growth : D o (Src e)<D o (Dst e)) : D o (Src h)<D o (Dst h) := by
    obtain ⟨source,tip,toF,toH⟩ := filled_square_source_tip_agreement disc K s
    have latE := filled_germ_level_change disc K geometry embed loops o e
    have latF := filled_germ_level_change disc K geometry embed loops o f
    have latG := filled_germ_level_change disc K geometry embed loops o g
    have latH := filled_germ_level_change disc K geometry embed loops o h
    rw [←toF,tip] at latF
    rw [←source,toH] at latG
    by_contra! drop
    have eqA : D o (Dst f)=D o (Src e) := by rw [tip]; omega
    have eqB : D o (Src h)=D o (Dst e) := by omega
    have rotated := filled_square_rotate_corner disc K s
    have rotatedEnds := filled_square_source_tip_agreement disc K rotated
    have downA : D o (Dst (Rev e))+1=D o (Src (Rev e)) := by
      rw [filled_germ_reverse_source,filled_germ_reverse_target]
      omega
    have downD : D o (Dst f)+1=D o (Src (Rev e)) := by rw [eqA,filled_germ_reverse_source];omega
    have apart : Dst (Rev e)≠Dst f := by
      rw [filled_germ_reverse_target]
      exact (filled_square_distinct_diagonals disc K embed s).2
    obtain ⟨p,q,new,lower⟩ := filled_germs_have_descending_square disc K geometry embed loops o
      rotatedEnds.1 apart downA downD
    obtain ⟨read,_⟩ := geometry.unique new rotated
    rw [read,filled_germ_reverse_target,toH,eqB] at lower
    omega
  simp only [←filled_depth_eq_distance disc K geometry embed loops o]
  refine ⟨forward square,?_⟩
  have other := filled_square_swap_paths disc K
    (filled_square_rotate_corner disc K (filled_square_swap_paths disc K square))
  exact forward other

include embed in
theorem all_height_filling_has_metric_grading (flag : OrbitLinkFlag seeds disc K)
    (unique : ∀ n,(germSystem disc).UniqueClique K n) (o : FilledOrbitVertex disc K) :
    ∃ B : WellNestedWordProblem.CubicalGeometry.SquarePaths.Graded (FilledOrbitVertex disc K),
      (∀ x y,B.edge x y ↔ (H).Adj x y) ∧ ∀ x,B.level x=(H).dist o x := by
  let localGeometry := filledSquareGeometryOfFlag disc K embed flag (unique 2)
  exact ⟨filledGrading disc K localGeometry embed loops o,fun _ _=>Iff.rfl,
    filled_depth_eq_distance disc K localGeometry embed loops o⟩

end
end WellNestedWordProblem.Geometry.Walls.CubicalCenter

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.all_height_filling_has_metric_grading
#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.filled_square_opposite_edge_distance_comparison
