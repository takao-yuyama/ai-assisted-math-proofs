import WellNestedWordProblem.CubicalGeometry.FilledGerms

/-! Every closed reading on directed edge orbits is trivial
around a loop in the filled complex. The only relations used
are reversals and the actual projected square boundaries. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.CubicalGeometry.SquarePaths
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {G : Type} [GroupLaw G] {seeds : List (Set G)} (disc : Discrete seeds) (K : Subgroup G)

def FilledSquare (e f g h : FilledOrbitGerm disc K) : Prop :=
  ∃ (x y z w : Vertices seeds) (xy : (dualGraph seeds).Adj x.val y.val)
    (yw : (dualGraph seeds).Adj y.val w.val) (xz : (dualGraph seeds).Adj x.val z.val)
    (zw : (dualGraph seeds).Adj z.val w.val), y≠z ∧ x≠w ∧
      e=filledGerm disc K ⟨x,y,xy⟩ ∧ f=filledGerm disc K ⟨y,w,yw⟩ ∧
      g=filledGerm disc K ⟨x,z,xz⟩ ∧ h=filledGerm disc K ⟨z,w,zw⟩

theorem filled_square_source_tip_agreement
    {e f g h : FilledOrbitGerm disc K} (square : FilledSquare disc K e f g h) :
    filledGermSource disc K e=filledGermSource disc K g ∧
    filledGermTarget disc K f=filledGermTarget disc K h ∧
    filledGermTarget disc K e=filledGermSource disc K f ∧
    filledGermTarget disc K g=filledGermSource disc K h := by
  obtain ⟨x,y,z,w,xy,yw,xz,zw,different,away,rfl,rfl,rfl,rfl⟩ := square
  exact ⟨rfl,rfl,rfl,rfl⟩

inductive FilledGermPath : FilledOrbitVertex disc K→FilledOrbitVertex disc K→
    List (FilledOrbitGerm disc K)→Prop
  | nil (x) : FilledGermPath x x []
  | cons (e) {y p} : FilledGermPath (filledGermTarget disc K e) y p →
      FilledGermPath (filledGermSource disc K e) y (e::p)

theorem filled_germ_path_append {x y z : FilledOrbitVertex disc K}
    {p q : List (FilledOrbitGerm disc K)} (first : FilledGermPath disc K x y p)
    (last : FilledGermPath disc K y z q) : FilledGermPath disc K x z (p++q) := by
  induction first with
  | nil => exact last
  | cons e _ ih => exact .cons e (ih last)

variable {B : Type} [Group B]

structure FilledSquareReading where
  read : FilledOrbitGerm disc K→B
  inverse : ∀ e,read (reverseFilledGerm disc K e)=(read e)⁻¹
  square : ∀ {e f g h},FilledSquare disc K e f g h → read e*read f=read g*read h

theorem filled_germ_reading_loop (loops : CubicalOrbitLoops seeds disc K)
    (reading : FilledSquareReading (B:=B) disc K) {u : FilledOrbitVertex disc K}
    {p : List (FilledOrbitGerm disc K)} (path : FilledGermPath disc K u u p) :
    (p.map reading.read).prod=1 := by
  classical
  let _ := vertexAction disc
  let _ := germAction disc
  let weight (x y : Vertices seeds) : B :=
    if edge : (dualGraph seeds).Adj x.val y.val then reading.read (filledGerm disc K ⟨x,y,edge⟩) else 1
  have ofEdge {x y : Vertices seeds} (edge : (dualGraph seeds).Adj x.val y.val) :
      weight x y=reading.read (filledGerm disc K ⟨x,y,edge⟩) := dite_eq_left edge
  have closed : Closed (principalGrading seeds) weight := by
    constructor
    · intro x y edge
      rw [ofEdge edge,ofEdge (show (dualGraph seeds).Adj y.val x.val from edge.symm)]
      exact reading.inverse (filledGerm disc K ⟨x,y,edge⟩)
    · intro x y z w xy yw xz zw ne away
      rw [ofEdge xy,ofEdge yw,ofEdge xz,ofEdge zw]
      exact reading.square ⟨x,y,z,w,xy,yw,xz,zw,ne,away,rfl,rfl,rfl,rfl⟩
  have equiv (k : K) {x y : Vertices seeds} (e : (principalGrading seeds).edge x y) :
      weight (k.val • x) (k.val • y)=weight x y := by
    rw [ofEdge e,ofEdge (show (dualGraph seeds).Adj (k.val • x).val (k.val • y).val from translate_edge k.val e)]
    let a : Germ seeds := ⟨x,y,e⟩
    have eq : filledGerm disc K (k.val • a)=filledGerm disc K a := Quotient.sound ⟨k,rfl⟩
    exact congrArg reading.read eq
  have lift {x y : FilledOrbitVertex disc K} {r : List (FilledOrbitGerm disc K)}
      (walk : FilledGermPath disc K x y r) :
      ∃ s : List (Vertices seeds×Vertices seeds),
        OrbitWalk (principalGrading seeds) K x y s ∧
        (s.map (fun a=>weight a.1 a.2)).prod=(r.map reading.read).prod := by
    induction walk with
    | nil x => exact ⟨[],.nil x,rfl⟩
    | cons e walk ih =>
      obtain ⟨a,rfl⟩ := Quotient.mk_surjective e
      obtain ⟨s,rep,value⟩ := ih
      refine ⟨(a.base,a.tip)::s,.cons a.edge rep,?_⟩
      change weight a.base a.tip*(s.map (fun a=>weight a.1 a.2)).prod=_
      rw [ofEdge a.edge,value]
      rfl
  obtain ⟨s,walk,value⟩ := lift path
  exact value.symm.trans (filled_orbit_loop_value disc K loops weight closed equiv walk)

end
end WellNestedWordProblem.Geometry.Walls.CubicalCenter

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.filled_germ_reading_loop
