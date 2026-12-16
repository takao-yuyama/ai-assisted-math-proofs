import WellNestedWordProblem.CubicalGeometry.LinkFiniteBalls
import WellNestedWordProblem.CubicalGeometry.LinkGerms

/-! With finite positive-dimensional cell stabilizers, the single
finite list of link exclusions for the whole cube action lies in the
ambient group. All its conjugates are avoided by a sufficiently long
filling that is injective on an ordinary ball. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter
open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.CubicalGeometry.LinkOrbit Classical
attribute [local instance] Electric.Combing.toGroup
variable {G : Type} [GroupLaw G] {seeds : List (Set G)}

def FiniteEdgeStabs (seeds : List (Set G)) : Prop := ∀x y : Vertices seeds,(dualGraph seeds).Adj x.val y.val →
  Finite (stabilizer {x.val,y.val})

def LinkSeparated (seeds : List (Set G)) (disc : Discrete seeds) (K : Subgroup G) (n : Nat) : Prop :=
  let _ := germAction disc
  ShortInjective K (germGraph seeds) n

theorem germ_stabilizers (disc : Discrete seeds) (finite : FiniteEdgeStabs seeds) :
    let _ := germAction disc
    ∀a : Germ seeds,Finite (MulAction.stabilizer G a) := by
  let _ := germAction disc
  dsimp only
  intro a
  let edge : Finset (Orientation seeds) := {a.base.val,a.tip.val}
  have _ : Finite (stabilizer edge) := finite a.base a.tip a.edge
  have incl : MulAction.stabilizer G a ≤ stabilizer edge := by
    intro g hg
    have fix := MulAction.mem_stabilizer_iff.mp hg
    have fb : translateChoice g a.base.val=a.base.val := congrArg (fun b : Germ seeds => b.base.val) fix
    have ft : translateChoice g a.tip.val=a.tip.val := congrArg (fun b : Germ seeds => b.tip.val) fix
    apply preserves_iff.mpr
    simp [edge,fb,ft]
  exact Finite.of_injective (Subgroup.inclusion incl) (Subgroup.inclusion_injective _)

theorem link_exclusions (disc : Discrete seeds) (L : LocalFamily seeds) (finite : FiniteEdgeStabs seeds) (n : Nat) :
    ∃bad : Finset G,1∉bad ∧ ∀K : Subgroup G,K.Normal → (∀g∈bad,g∉K) → LinkSeparated seeds disc K n := by
  let _ := germAction disc
  obtain ⟨R,vertices,edge⟩ := germ_orbits disc L
  apply finite_forbidden (germGraph seeds) (germ_move disc) R vertices (R×ˢR) _ (germ_stabilizers disc finite) n
  intro a b h
  obtain ⟨g,ra,rb⟩ := edge a b h
  exact ⟨g,Finset.mem_product.mpr ⟨ra,rb⟩⟩

theorem link_exclusion_radius {T : Type} {ev : T→G} (m : MullerSchupp.CenterGeometry.Marking ev)
    (disc : Discrete seeds) (L : LocalFamily seeds) (finite : FiniteEdgeStabs seeds) (n : Nat) :
    ∃r : Nat, ∀K : Subgroup G,∀_ : K.Normal,
      (∀g∈K,m.norm.len g≤r → g=1) → LinkSeparated seeds disc K n := by
  classical
  obtain ⟨bad,notOne,avoid⟩ := link_exclusions disc L finite n
  refine ⟨bad.sup m.norm.len,?_⟩
  intro K normal empty
  apply avoid K normal
  intro x hx inside
  exact notOne (empty x inside (Finset.le_sup (f:=m.norm.len) hx) ▸ hx)

#print axioms link_exclusion_radius
end WellNestedWordProblem.Geometry.Walls.CubicalCenter
