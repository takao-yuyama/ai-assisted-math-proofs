import WellNestedWordProblem.CubicalGeometry.OrbitSheetRepresentation

/-! Completing a fibre-dependent partial sheet construction
gives the equivariant closed reading on the original cube
graph and a finite quotient of the filled group. -/
namespace WellNestedWordProblem.CubicalGeometry.SquarePaths

noncomputable section

variable {G V U : Type} [Group G] [MulAction G V] {B : Graded V}
variable (P : PartialChamberSheets B U)

def PartialChamberSheets.completedAction
    (total : ∀ {x y},B.edge x y → ∀ s,∃ t,P.edge x y s t)
    (act : G→V→Equiv.Perm U)
    (identity : ∀ x,act 1 x=1) (product : ∀ g h x,act (g*h) x=act g (h • x)*act h x)
    (move : ∀ (g : G) {x y},B.edge x y → B.edge (g • x) (g • y))
    (natural : ∀ (g : G) {x y},B.edge x y → ∀ {s t},P.edge x y s t →
      P.edge (g • x) (g • y) (act g x s) (act g y t)) : ChamberSheets B G (Equiv.Perm U) where
  edge := P.closedReading (fun e=>total e)
  closed := P.reading_closed (fun e=>total e)
  act := act
  identity := identity
  product := product
  natural := by
    intro g x y e
    apply Equiv.ext
    intro t
    let read := P.closedReading (fun e=>total e)
    change read (g • x) (g • y) (act g y t)=act g x (read x y t)
    apply (P.reading_iff (fun e=>total e) (move g e) _ _).mpr
    exact natural g e ((P.reading_iff (fun e=>total e) e _ _).mp rfl)

end
end WellNestedWordProblem.CubicalGeometry.SquarePaths

namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.CubicalGeometry.SquarePaths
attribute [local instance] Electric.Combing.toGroup

noncomputable section

variable {G Q U : Type} [GroupLaw G] [GroupLaw Q] {seeds : List (Set G)}
variable (disc : Discrete seeds)

theorem separate_of_completed_orbit_sheets [Finite U]
    (π : G→*Q) (sur : Function.Surjective π) (loops : CubicalOrbitLoops seeds disc π.ker)
    (P : PartialChamberSheets (principalGrading seeds) U)
    (total : ∀ {x y},(principalGrading seeds).edge x y → ∀ s,∃ t,P.edge x y s t)
    : letI := vertexAction disc
    ∀ (act : G→Vertices seeds→Equiv.Perm U),
    (∀ x,act 1 x=1) → (∀ g h x,act (g*h) x=act g (h • x)*act h x) →
    (∀ (g : G) {x y},(principalGrading seeds).edge x y → ∀ {s t},P.edge x y s t →
      P.edge (g • x) (g • y) (act g x s) (act g y t)) →
    (∀ (k : π.ker) x,act k.val x=1) →
    ∀ (g : G) (x : Vertices seeds) (p : (principalGrading seeds).walkGraph.Walk x (g • x)),
      walkProduct (principalGrading seeds) (P.closedReading (fun e=>total e)) p*act g x≠1 →
      ∃ K : FiniteIndexNormalSubgroup Q,π g∉K := by
  let _ := vertexAction disc
  intro act identity product natural trivial g x p detected
  let D := P.completedAction (fun e=>total e) act identity product
    (fun h _ _ e=>translate_edge h e) (fun h _ _ e _ _ match_=>natural h e match_)
  exact prime_detected_by_orbit_sheet_path disc π sur loops D trivial g x p detected

end
end WellNestedWordProblem.Geometry.Walls.CubicalCenter

#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.separate_of_completed_orbit_sheets
