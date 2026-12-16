import WellNestedWordProblem.MalnormalSpecialQuotients.PreferredPhysicalWallLabels
import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinSignedUnit
import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinConnectedWallParity
import WellNestedWordProblem.MalnormalSpecialQuotients.WallHalfspacesFromDistances

/-! Ordered unit edges in a convex carrier correspond to native
positive tangents with a sign. A carrier isometry therefore
transports tangents bijectively up to reversing their signs. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge WellNestedWordProblem.Geometry
noncomputable section

variable {L V : Type} [Fintype L] [Finite V] {E : L → L → Prop}
variable (X : Local E V) (o : V) (A : Set (sites X o))

abbrev OrderedCarrierEdge := {e : A × A // (metric X o).d e.1.val e.2.val = 1}

def tangentStart (e : CarrierTangent X o A × Bool) : A :=
  if e.2 then tangentInitial X o e.1 else tangentTerminal X o e.1

def tangentEnd (e : CarrierTangent X o A × Bool) : A :=
  if e.2 then tangentTerminal X o e.1 else tangentInitial X o e.1

omit [Fintype L] [Finite V] in
theorem signed_tangent_advance (e : CarrierTangent X o A × Bool) :
    (tangentEnd X o A e).val.val =
      (tangentStart X o A e).val.val * letter E (e.1.1,e.2) := by
  obtain ⟨d,s⟩ := e
  cases s
  · change d.2.val.initial.val = d.2.val.terminal.val * (gen E d.1)⁻¹
    rw [d.2.val.advance, mul_inv_cancel_right]
  · exact d.2.val.advance

def orderedCarrierEdgeOfTangent (ir : ∀ a, ¬E a a) (e : CarrierTangent X o A × Bool) :
    OrderedCarrierEdge X o A := by
  refine ⟨⟨tangentStart X o A e,tangentEnd X o A e⟩,?_⟩
  obtain ⟨⟨a,d⟩,s⟩ := e
  have one := developed_artin_metric_is_separator_count ir d.val.initial d.val.terminal
  rw [developed_artin_edge_crosses_its_wall (⟨a,d.val⟩ : ArtinDevelopedEdge X o),Set.ncard_singleton] at one
  cases s
  · exact ((metric X o).symm _ _).trans one
  · exact one

theorem ordered_carrier_edge_of_tangent_bijective (ir : ∀ a, ¬E a a) :
    Function.Bijective (orderedCarrierEdgeOfTangent X o A ir) := by
  constructor
  · intro p q eq
    have h₀ : tangentStart X o A p = tangentStart X o A q :=
      congrArg (fun e : OrderedCarrierEdge X o A => e.val.1) eq
    have h₁ : tangentEnd X o A p = tangentEnd X o A q :=
      congrArg (fun e : OrderedCarrierEdge X o A => e.val.2) eq
    have step := (signed_tangent_advance X o A p).symm.trans
      ((congrArg (fun u : A => u.val.val) h₁).trans (signed_tangent_advance X o A q))
    rw [h₀] at step
    have label := letter_injective (E:=E) (mul_left_cancel step)
    obtain ⟨⟨a,e⟩,s⟩ := p
    obtain ⟨⟨b,d⟩,t⟩ := q
    change (a,s) = (b,t) at label
    rcases Prod.ext_iff.mp label with ⟨rfl,rfl⟩
    have same : e.val.initial = d.val.initial ∧ e.val.terminal = d.val.terminal := by
      cases s
      · exact ⟨congrArg Subtype.val h₁,congrArg Subtype.val h₀⟩
      · exact ⟨congrArg Subtype.val h₀,congrArg Subtype.val h₁⟩
    have eq : e=d := by
      apply Subtype.ext
      rcases e with ⟨⟨ei,et,_,_⟩,_⟩
      rcases d with ⟨⟨di,dt,_,_⟩,_⟩
      dsimp only at same
      rcases same with ⟨rfl,rfl⟩
      rfl
    rw [eq]
  · rintro ⟨⟨x,y⟩,unit⟩
    obtain ⟨a,d,⟨first,last⟩|⟨first,last⟩⟩ := developed_metric_unit_is_native_edge unit
    · refine ⟨⟨⟨a,d,first.symm ▸ x.property,last.symm ▸ y.property⟩,true⟩,?_⟩
      apply Subtype.ext
      exact Prod.ext (Subtype.ext first) (Subtype.ext last)
    · refine ⟨⟨⟨a,d,first.symm ▸ y.property,last.symm ▸ x.property⟩,false⟩,?_⟩
      apply Subtype.ext
      exact Prod.ext (Subtype.ext last) (Subtype.ext first)

def tangentEquivOrderedCarrierEdge (ir : ∀ a, ¬E a a) :
    CarrierTangent X o A × Bool ≃ OrderedCarrierEdge X o A :=
  Equiv.ofBijective (orderedCarrierEdgeOfTangent X o A ir)
    (ordered_carrier_edge_of_tangent_bijective X o A ir)

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.tangentEquivOrderedCarrierEdge
