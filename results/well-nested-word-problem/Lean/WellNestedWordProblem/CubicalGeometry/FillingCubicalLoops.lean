import WellNestedWordProblem.CubicalGeometry.FillingOrbitLoops
import WellNestedWordProblem.CubicalGeometry.DualSquareCell

/-! The orbit loop relations are boundaries of genuine cubes in the
original complex, along with elementary edge cancellations and
identifications of a lifted edge with one of its translates. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter
open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.CubicalGeometry.Depth WellNestedWordProblem.CubicalGeometry.SquarePaths Classical
attribute [local instance] Electric.Combing.toGroup
variable {G : Type} [GroupLaw G] {seeds : List (Set G)}

def cellRelations (seeds : List (Set G)) (disc : Discrete seeds) (K : Subgroup G) :
    Set (FreeGroup (Vertices seeds×Vertices seeds)) :=
  let _ := vertexAction disc
  {w | (∃x y : Vertices seeds,(dualGraph seeds).Adj x.val y.val ∧ w=letter y x*letter x y) ∨
    (∃(g : K) (x y : Vertices seeds),(dualGraph seeds).Adj x.val y.val ∧ w=letter (g•x) (g•y)*(letter x y)⁻¹) ∨
    ∃a b c d : Vertices seeds,IsDualCube {a.val,b.val,c.val,d.val} ∧
      a≠d ∧ b≠c ∧ (dualGraph seeds).Adj a.val b.val ∧ (dualGraph seeds).Adj b.val d.val ∧
      (dualGraph seeds).Adj a.val c.val ∧ (dualGraph seeds).Adj c.val d.val ∧
      w=(letter a b*letter b d)*(letter a c*letter c d)⁻¹}

def CubicalOrbitLoops (seeds : List (Set G)) (disc : Discrete seeds) (K : Subgroup G) : Prop :=
  let _ := vertexAction disc
  ∀u,∀s : List (Vertices seeds×Vertices seeds), OrbitWalk (principalGrading seeds) K u u s →
    (s.map FreeGroup.of).prod∈Subgroup.normalClosure (cellRelations seeds disc K)

theorem filling_cubical_orbit_loops (disc : Discrete seeds) (L : LocalFamily seeds)
    (F : Family (fun r : L.cells => pointGroup r.val)) (K : ∀r : L.cells,Subgroup (pointGroup r.val))
    (bad : ∀c : F.configs,Finset (setwise G c.val)) (f : Filling F K bad) : CubicalOrbitLoops seeds disc f.kernel := by
  let _ := vertexAction disc
  intro u s loop_
  have incl : ∀w, Relator (principalGrading seeds) f.kernel w → w∈cellRelations seeds disc f.kernel := by
    intro w h
    cases h with
    | back e => exact Or.inl ⟨_,_,e,rfl⟩
    | translate g e => exact Or.inr (Or.inl ⟨g,_,_,e,rfl⟩)
    | square ab bd ac cd bc ad => exact Or.inr (Or.inr ⟨_,_,_,_,actual_square ab bd ac cd bc ad,ad,bc,ab,bd,ac,cd,rfl⟩)
  exact Subgroup.normalClosure_le_normal (fun x hx => Subgroup.subset_normalClosure (incl x hx))
    (filling_orbit_loops disc L F K bad f u s loop_)

#print axioms filling_cubical_orbit_loops
end WellNestedWordProblem.Geometry.Walls.CubicalCenter
