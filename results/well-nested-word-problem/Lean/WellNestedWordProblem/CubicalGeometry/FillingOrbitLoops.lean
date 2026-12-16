import WellNestedWordProblem.CubicalGeometry.FillingOrbitSquares
import Mathlib.GroupTheory.PresentedGroup

/-! Every loop in the orbit of the dual graph represents a product of
conjugates of projected square boundaries and edge identifications.
The generators retain both ends of each actual lifted edge, so
different edges with the same pair of orbit endpoints are allowed. -/
namespace WellNestedWordProblem.CubicalGeometry.SquarePaths
variable {V H : Type} [Group H] [MulAction H V]

def letter (x y : V) : FreeGroup (V×V) := FreeGroup.of (x,y)

inductive Relator (B : Graded V) (H : Type) [Group H] [MulAction H V] : FreeGroup (V×V) → Prop
  | back {x y} (e : B.edge x y) : Relator B H (letter y x*letter x y)
  | translate (g : H) {x y} (e : B.edge x y) : Relator B H (letter (g•x) (g•y)*(letter x y)⁻¹)
  | square {a b c d} (e1 : B.edge a b) (e2 : B.edge b d) (e3 : B.edge a c) (e4 : B.edge c d)
      (ne : b≠c) (apart : a≠d) : Relator B H ((letter a b*letter b d)*(letter a c*letter c d)⁻¹)

inductive OrbitWalk (B : Graded V) (H : Type) [Group H] [MulAction H V] :
    Quotient (MulAction.orbitRel H V) → Quotient (MulAction.orbitRel H V) → List (V×V) → Prop
  | nil (u) : OrbitWalk B H u u []
  | cons {x y : V} {v s} : B.edge x y → OrbitWalk B H ⟦y⟧ v s → OrbitWalk B H ⟦x⟧ v ((x,y)::s)

theorem loop_in_square_closure (B : Graded V)
    (integration : ∀(A : Type) [Group A] (f : V→V→A), Closed B f →
      (∀(g:H) {x y},B.edge x y → f (g•x) (g•y)=f x y) →
      ∃F : Quotient (MulAction.orbitRel H V) → A, ∀{x y},B.edge x y → F ⟦x⟧*f x y=F ⟦y⟧)
    {u} {s : List (V×V)} (loop_ : OrbitWalk B H u u s) :
    (s.map FreeGroup.of).prod∈Subgroup.normalClosure (Relator B H) := by
  let R : Set (FreeGroup (V×V)) := {w | Relator B H w}
  let A := PresentedGroup R
  let π := PresentedGroup.mk R
  let f (x y : V) : A := π (letter x y)
  have one {w : FreeGroup (V×V)} (hw : Relator B H w) : π w=1 :=
    PresentedGroup.one_of_mem (rels:=R) hw
  have closed : Closed B f := {
    inverse := by
      intro x y e
      have rel := one (Relator.back e (H:=H))
      rw [map_mul] at rel
      exact eq_inv_of_mul_eq_one_left rel
    square := by
      intro a b c d e1 e2 e3 e4 ne apart
      have rel := one (Relator.square e1 e2 e3 e4 ne apart (H:=H))
      simpa only [map_mul,map_inv,mul_inv_eq_one] using rel }
  obtain ⟨F,val⟩ := integration A f closed (by
    intro g x y e
    have rel := one (Relator.translate g e)
    exact mul_inv_eq_one.mp (by simpa only [map_mul,map_inv] using rel))
  have path {u v s} (p : OrbitWalk B H u v s) : F u*π (s.map FreeGroup.of).prod=F v := by
    induction p with
    | nil => simp
    | @cons x y v s e rest ih =>
      simp only [List.map_cons,List.prod_cons,map_mul,←mul_assoc]
      change F ⟦x⟧*f x y*π (s.map FreeGroup.of).prod=_
      rw [val e]; exact ih
  have zero : π (s.map FreeGroup.of).prod=1 := mul_left_cancel
    (by simpa using path loop_ : F u*π (s.map FreeGroup.of).prod=F u*1)
  exact PresentedGroup.mk_eq_one_iff.mp (show PresentedGroup.mk R (s.map FreeGroup.of).prod=1 from zero)

end WellNestedWordProblem.CubicalGeometry.SquarePaths

namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter
open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.CubicalGeometry.Depth WellNestedWordProblem.CubicalGeometry.SquarePaths Classical
attribute [local instance] Electric.Combing.toGroup
variable {G : Type} [GroupLaw G] {seeds : List (Set G)}

def OrbitLoops (seeds : List (Set G)) (disc : Discrete seeds) (K : Subgroup G) : Prop :=
  let _ := vertexAction disc
  ∀u,∀s : List (Vertices seeds×Vertices seeds), OrbitWalk (principalGrading seeds) K u u s →
    (s.map FreeGroup.of).prod∈Subgroup.normalClosure (Relator (principalGrading seeds) K)

theorem filling_orbit_loops (disc : Discrete seeds) (L : LocalFamily seeds)
    (F : Family (fun r : L.cells => pointGroup r.val)) (K : ∀r : L.cells,Subgroup (pointGroup r.val))
    (bad : ∀c : F.configs,Finset (setwise G c.val)) (f : Filling F K bad) : OrbitLoops seeds disc f.kernel := by
  let _ := vertexAction disc
  intro u s loop_
  exact loop_in_square_closure (principalGrading seeds) (filling_orbit_exact disc L F K bad f) loop_

#print axioms filling_orbit_loops
end WellNestedWordProblem.Geometry.Walls.CubicalCenter
