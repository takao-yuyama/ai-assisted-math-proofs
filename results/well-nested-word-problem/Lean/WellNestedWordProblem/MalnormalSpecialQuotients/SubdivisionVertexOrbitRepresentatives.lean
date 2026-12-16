import WellNestedWordProblem.MalnormalSpecialQuotients.SubdivisionEdgeMatchAssembly
import WellNestedWordProblem.MalnormalSpecialQuotients.MarkedTreeOrbitIncidences

/-! A one-edge subdivision has the old vertex orbits and one
extra orbit represented by the midpoint of the chosen edge. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls.Subdivision

open SimpleGraph WellNestedWordProblem.Geometry MullerSchupp.GroupTreeSubdivision WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling
open MullerSchupp.GroupComparisons (GroupLaw)
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {G V : Type} [GroupLaw G] [MulAction G V]
variable {X : SimpleGraph V} (tree : X.IsTree) (o : V) [Fact (WNPlane.TreeAction.Preserves G X)]
local notation "moves" => (Fact.out : WNPlane.TreeAction.Preserves G X)
local instance instMulActionNode_wNMSQTSubdivisionVertexOrbitRepresentatives : MulAction G (Node tree o) := action tree o moves

def subdivisionOrbitRepresentative (e : X.Dart) : Orbit G V ⊕ Unit → Node tree o
  | .inl i => .inl i.out
  | .inr _ => .inr (dartMidpoint tree o e)

theorem subdivision_orbit_representatives_injective (e : X.Dart) :
    Function.Injective (vertexClass G ∘ subdivisionOrbitRepresentative (G:=G) tree o e) := by
  rintro (i|i) (j|j) eq
  · apply congrArg Sum.inl
    obtain ⟨g, read⟩ := Quotient.exact eq
    change g • (Sum.inl j.out : Node tree o) = Sum.inl i.out at read
    rw [smul_primary tree o moves] at read
    have rep : vertexClass G i.out=vertexClass G j.out := Quotient.sound
      (MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr ⟨g,Sum.inl_injective read⟩))
    exact (Quotient.out_eq i).symm.trans (rep.trans (Quotient.out_eq j))
  · obtain ⟨g, read⟩ := Quotient.exact eq
    change g • (Sum.inr (dartMidpoint tree o e) : Node tree o) = Sum.inl i.out at read
    rw [smul_midpoint tree o moves] at read
    cases read
  · obtain ⟨g, read⟩ := Quotient.exact eq
    change g • (Sum.inl j.out : Node tree o) = Sum.inr (dartMidpoint tree o e) at read
    rw [smul_primary tree o moves] at read
    cases read
  · exact congrArg Sum.inr (Subsingleton.elim i j)

private theorem midpoint_is_in_chosen_orbit (e : X.Dart)
    (one : ∀ x y, X.Adj x y → Cross G e.fst e.snd x y) (m : Midpoint tree o) :
    ∃ g : G, g • (Sum.inr (dartMidpoint tree o e) : Node tree o) = Sum.inr m := by
  let p := (WNPlane.TreeAction.rooted tree o).parent
  have edge : X.Adj m.val (p m.val) :=
    (WNPlane.TreeAction.adjacency tree o _ _).mp (.inl ⟨m.property,rfl⟩)
  let d : X.Dart := ⟨(m.val,p m.val),edge⟩
  have reading : dartMidpoint tree o d = m := (dart_midpoint_eq_iff tree o d m).mpr (.inl ⟨rfl,rfl⟩)
  let _ := treeDartAction (G:=G) moves
  obtain ⟨g, normal|reverse⟩ := one d.fst d.snd d.adj
  · have eq : g • e = d := Dart.ext _ _ (Prod.ext normal.1 normal.2)
    exact ⟨g, (dart_midpoint_natural tree o moves g e).symm.trans
      (congrArg (fun w=>Sum.inr (dartMidpoint tree o w)) eq |>.trans (congrArg Sum.inr reading))⟩
  · have eq : g • e.symm = d := Dart.ext _ _ (Prod.ext reverse.2 reverse.1)
    refine ⟨g,?_⟩
    rw [←midpoint_of_reversed_dart tree o e, ←dart_midpoint_natural tree o moves g e.symm, eq, reading]

theorem subdivision_orbit_representatives_surjective (e : X.Dart)
    (one : ∀ x y, X.Adj x y → Cross G e.fst e.snd x y) :
    Function.Surjective (vertexClass G ∘ subdivisionOrbitRepresentative (G:=G) tree o e) := by
  intro i
  obtain ⟨u,rfl⟩ := Quotient.mk_surjective i
  cases u with
  | inl u =>
      refine ⟨Sum.inl (vertexClass G u), Quotient.sound ?_⟩
      refine ⟨(vertexTransport G u)⁻¹,?_⟩
      change (vertexTransport G u)⁻¹ • (Sum.inl u : Node tree o) = Sum.inl (vertexClass G u).out
      rw [smul_primary tree o moves]
      exact congrArg Sum.inl (inv_smul_eq_iff.mpr (vertex_transport_smul G u).symm)
  | inr m =>
      obtain ⟨g, read⟩ := midpoint_is_in_chosen_orbit tree o e one m
      exact ⟨Sum.inr (), Quotient.sound ⟨g⁻¹,inv_smul_eq_iff.mpr read.symm⟩⟩

def subdivisionOrbitEquiv (e : X.Dart) (one : ∀ x y, X.Adj x y → Cross G e.fst e.snd x y) :
    Orbit G V ⊕ Unit ≃ Orbit G (Node tree o) :=
  Equiv.ofBijective (vertexClass G ∘ subdivisionOrbitRepresentative (G:=G) tree o e)
    ⟨subdivision_orbit_representatives_injective tree o e,
      subdivision_orbit_representatives_surjective tree o e one⟩

end
end WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls.Subdivision

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls.Subdivision.subdivisionOrbitEquiv
