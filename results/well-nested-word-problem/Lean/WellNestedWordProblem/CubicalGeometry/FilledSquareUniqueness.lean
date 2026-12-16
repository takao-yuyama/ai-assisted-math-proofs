import WellNestedWordProblem.CubicalGeometry.FilledSquareTransport
import WellNestedWordProblem.CubicalGeometry.DualSquareCell

/-! Two first germs determine the rest of a square after a
link-separated filling. The injectivity on original cells
also keeps its four orbit vertices distinct. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.CubicalGeometry.LinkOrbit
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {G : Type} [GroupLaw G] {seeds : List (Set G)} (disc : Discrete seeds) (K : Subgroup G)

theorem filled_square_swap_paths {e f g h : FilledOrbitGerm disc K}
    (square : FilledSquare disc K e f g h) : FilledSquare disc K g h e f := by
  obtain ⟨x,y,z,w,xy,yw,xz,zw,ne,away,rfl,rfl,rfl,rfl⟩ := square
  exact ⟨x,z,y,w,xz,zw,xy,yw,ne.symm,away,rfl,rfl,rfl,rfl⟩

theorem filled_square_rotate_corner {e f g h : FilledOrbitGerm disc K}
    (square : FilledSquare disc K e f g h) :
    FilledSquare disc K (reverseFilledGerm disc K e) g f (reverseFilledGerm disc K h) := by
  obtain ⟨x,y,z,w,xy,yw,xz,zw,ne,away,rfl,rfl,rfl,rfl⟩ := square
  exact ⟨y,x,w,z,xy.symm,xz,yw,zw.symm,away,ne,rfl,rfl,rfl,rfl⟩

theorem filled_square_distinct_diagonals (embed : CellsEmbedded seeds K)
    {e f g h : FilledOrbitGerm disc K} (square : FilledSquare disc K e f g h) :
    filledGermTarget disc K e≠filledGermTarget disc K g ∧
    filledGermSource disc K e≠filledGermTarget disc K f := by
  classical
  obtain ⟨x,y,z,w,xy,yw,xz,zw,ne,away,rfl,rfl,rfl,rfl⟩ := square
  let c : Finset (Orientation seeds) := {x.val,y.val,z.val,w.val}
  have src : x.val∈c := by simp [c]
  have good := dual_cube_good_of_reachable_corner (actual_square xy yw xz zw ne away) src
  have inj := filled_cube_vertex_injective disc K embed good
  have unique {a b : Vertices seeds} (ha : a.val∈c) (hb : b.val∈c)
      (same : filledVertex disc K a=filledVertex disc K b) : a=b := by
    have eq := inj (a₁:=⟨a.val,ha⟩) (a₂:=⟨b.val,hb⟩) same
    exact Subtype.ext (congrArg (fun v : c=>v.val) eq)
  exact ⟨fun eq=>ne (unique (by simp [c]) (by simp [c]) eq),
    fun eq=>away (unique src (by simp [c]) eq)⟩

def OrbitCornerAlignment (disc : Discrete seeds) (K : Subgroup G) : Prop :=
  let _ := germAction disc
  ∀ a b c d : Germ seeds,(germGraph seeds).Adj a b → (germGraph seeds).Adj c d →
    filledGerm disc K a=filledGerm disc K c → filledGerm disc K b=filledGerm disc K d →
    ∃ k : K,k.val • a=c ∧ k.val • b=d

theorem orbit_corner_alignment_of_link_separation (sep : LinkSeparated seeds disc K 3) :
    OrbitCornerAlignment disc K := by
  let _ := germAction disc
  intro x y z w xy zw readX readY
  obtain ⟨k,matchX⟩ := Quotient.exact readX.symm
  have near : (germGraph seeds).Adj z (k.val • y) := matchX ▸ germ_move disc k.val xy
  have projY : filledGerm disc K (k.val • y)=filledGerm disc K y := Quotient.sound ⟨k,rfl⟩
  exact ⟨k,matchX,near_unique (germGraph seeds) sep (.inr near) (.inr zw) (projY.trans readY)⟩

theorem filled_square_determined_by_aligned_corner (align : OrbitCornerAlignment disc K)
    {e f g h f' h' : FilledOrbitGerm disc K}
    (first : FilledSquare disc K e f g h) (second : FilledSquare disc K e f' g h') :
    f=f' ∧ h=h' := by
  let _ := vertexAction disc
  let _ := germAction disc
  obtain ⟨x,y,z,w,xy,yw,xz,zw,ne,away,rfl,rfl,rfl,rfl⟩ := first
  obtain ⟨a,b,c,d,ab,bd,ac,cd,ne',away',eqE,eqF,eqG,eqH⟩ := second
  let ex : Germ seeds := ⟨x,y,xy⟩
  let gx : Germ seeds := ⟨x,z,xz⟩
  let ea : Germ seeds := ⟨a,b,ab⟩
  let ga : Germ seeds := ⟨a,c,ac⟩
  have move (k : K) (p : Germ seeds) : filledGerm disc K (k.val • p)=filledGerm disc K p :=
    Quotient.sound ⟨k,rfl⟩
  have corner : (germGraph seeds).Adj ex gx := ⟨rfl,ne,w,away,yw,zw⟩
  have corner' : (germGraph seeds).Adj ea ga := ⟨rfl,ne',d,away',bd,cd⟩
  obtain ⟨k,matchE,matchG⟩ := align ex gx ea ga corner corner' eqE eqG
  have atA : k.val • x=a := congrArg Germ.base matchE
  have atB : k.val • y=b := congrArg Germ.tip matchE
  have atC : k.val • z=c := congrArg Germ.tip matchG
  have liftedBD : (dualGraph seeds).Adj b.val (k.val • w).val := atB ▸ translate_edge k.val yw
  have liftedCD : (dualGraph seeds).Adj c.val (k.val • w).val := atC ▸ translate_edge k.val zw
  have liftedApart : a≠k.val • w := fun eq=>away ((MulAction.injective k.val) (atA.trans eq))
  have atD : k.val • w=d := square_opposite_vertex_unique ab ac ne' liftedBD liftedCD liftedApart bd cd away'
  have firstOut : k.val • (⟨y,w,yw⟩ : Germ seeds)=⟨b,d,bd⟩ := Germ.ext' atB atD
  have lastOut : k.val • (⟨z,w,zw⟩ : Germ seeds)=⟨c,d,cd⟩ := Germ.ext' atC atD
  exact ⟨((move k _).symm.trans (congrArg (filledGerm disc K) firstOut)).trans eqF.symm,
    ((move k _).symm.trans (congrArg (filledGerm disc K) lastOut)).trans eqH.symm⟩

theorem filled_square_determined_by_corner (sep : LinkSeparated seeds disc K 3)
    {e f g h f' h' : FilledOrbitGerm disc K}
    (first : FilledSquare disc K e f g h) (second : FilledSquare disc K e f' g h') :
    f=f' ∧ h=h' := by
  exact filled_square_determined_by_aligned_corner disc K (orbit_corner_alignment_of_link_separation disc K sep) first second

end
end WellNestedWordProblem.Geometry.Walls.CubicalCenter

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.filled_square_determined_by_corner
