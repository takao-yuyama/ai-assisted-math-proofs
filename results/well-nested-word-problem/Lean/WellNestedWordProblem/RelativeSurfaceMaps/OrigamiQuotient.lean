import WellNestedWordProblem.RelativeSurfaceMaps.Origami
import WellNestedWordProblem.RelativeSurfaceMaps.PeripheralFoldQuotient

/-! The quotient by an origami has the same peripheral visits and,
for the essential origamis, the same Euler characteristic. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.Origami

open WellNestedWordProblem.GraphPair WellNestedWordProblem.GraphPair.Whitehead WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Spanning

variable {I E : Type} {w : Multiword I E} {H : PeripheralGraph w} (A : Origami H)

abbrev PositiveEdge := {c : A.EdgeComponent // (A.edgeLabel c).2 = true}

def positiveEdge (e : H.E') : A.PositiveEdge :=
  ⟨A.edgeComponent (e, true), rfl⟩

theorem positiveEdge_surjective : Function.Surjective A.positiveEdge := by
  intro c
  obtain ⟨⟨e, b⟩, h⟩ := A.edgeComponent_surjective c.val
  have sign : b = true := by
    have signed := c.property
    rw [← h, A.edgeLabel_mk] at signed
    exact signed
  subst b
  exact ⟨e, Subtype.ext h⟩

def quotientSource (global : A.Global) (e : A.PositiveEdge) : A.VertexComponent :=
  A.quotientOrigin global e.val

def quotientTarget (global : A.Global) (e : A.PositiveEdge) : A.VertexComponent :=
  A.quotientOrigin global (A.reverseEdge e.val)

theorem source_positiveEdge (global : A.Global) (e : H.E') :
    A.quotientSource global (A.positiveEdge e) = A.vertexComponent (H.src e) := rfl

theorem target_positiveEdge (global : A.Global) (e : H.E') :
    A.quotientTarget global (A.positiveEdge e) = A.vertexComponent (H.dst e) := by
  change A.quotientOrigin global (A.reverseEdge (A.edgeComponent (e,true))) = _
  rw [A.reverseEdge_mk]
  rfl

/-- Two different visits at the same phase must still have distinct
vertices after passing to the quotient. -/
def SeparatesVisits : Prop :=
  ∀ {s t : H.Visit}, A.vertexComponent (H.vertex s) = A.vertexComponent (H.vertex t) →
    H.phase s = H.phase t → s = t

def quotientDart (a : Lit H.E') : Lit A.PositiveEdge := (A.positiveEdge a.1, a.2)

theorem origin_quotientDart (global : A.Global) (a : Lit H.E') :
    initialEnd (A.quotientSource global) (A.quotientTarget global) (A.quotientDart a) =
      A.vertexComponent (initialEnd H.src H.dst a) := by
  rcases a with ⟨e,b⟩
  cases b
  · exact A.target_positiveEdge global e
  · exact A.source_positiveEdge global e

/-- The actual finite quotient, using the two component sets for
vertices and oriented edges. -/
def quotient (global : A.Global) (separated : A.SeparatesVisits) : PeripheralGraph w where
  V := A.VertexComponent
  E' := A.PositiveEdge
  Visit := H.Visit
  finiteV := Finite.of_surjective _ A.vertexComponent_surjective
  finiteE := Finite.of_surjective _ A.positiveEdge_surjective
  src := A.quotientSource global
  dst := A.quotientTarget global
  label e := (A.edgeLabel e.val).1
  next := H.next
  dart s := A.quotientDart (H.dart s)
  phase := H.phase
  step s := by
    change initialEnd _ _ (A.quotientDart (flip (H.dart s))) = _
    rw [A.origin_quotientDart, A.origin_quotientDart, H.step]
  phase_next := H.phase_next
  dart_label s := H.dart_label s
  separated := by
    intro s t same phase
    rw [A.origin_quotientDart, A.origin_quotientDart] at same
    exact separated same phase

def projection (global : A.Global) (separated : A.SeparatesVisits) :
    Projection H (A.quotient global separated) where
  vertexMap := A.vertexComponent
  edgeMap := A.positiveEdge
  visitMap := Equiv.refl _
  source e := (A.source_positiveEdge global e).symm
  target e := (A.target_positiveEdge global e).symm
  label _ := rfl
  next _ := rfl
  dart _ := rfl
  phase _ := rfl

theorem quotient_edgesRead (global : A.Global) (separated : A.SeparatesVisits)
    (read : H.EdgesRead) : (A.quotient global separated).EdgesRead := by
  intro q
  obtain ⟨e, eq⟩ := A.positiveEdge_surjective q
  obtain ⟨s, at_e⟩ := read e
  exact ⟨s, (congrArg A.positiveEdge at_e).trans eq⟩

/-- Reversal is a bijection from the positive to the negative edges. -/
def positiveNegative : A.PositiveEdge ≃ {c : A.EdgeComponent // ¬ (A.edgeLabel c).2 = true} where
  toFun e := ⟨A.reverseEdge e.val, by simp [A.edgeLabel_reverse, opposite, e.property]⟩
  invFun c := ⟨A.reverseEdge c.val, by
    have neg : (A.edgeLabel c.val).2 = false := Bool.eq_false_of_not_eq_true c.property
    simp [A.edgeLabel_reverse, opposite, neg]⟩
  left_inv e := Subtype.ext (A.reverseEdge_involutive e.val)
  right_inv c := Subtype.ext (A.reverseEdge_involutive c.val)

theorem card_edgeComponents :
    Nat.card A.EdgeComponent = Nat.card A.PositiveEdge + Nat.card A.PositiveEdge := by
  classical
  let : Finite A.EdgeComponent := Finite.of_surjective _ A.edgeComponent_surjective
  have signs := Nat.card_congr (Equiv.sumCompl (fun c : A.EdgeComponent => (A.edgeLabel c).2 = true))
  rw [Nat.card_sum, ← Nat.card_congr A.positiveNegative] at signs
  exact signs.symm

/-- An essential quotient preserves the Euler defect of the marked graph. -/
theorem quotient_eulerDefect (essential : A.Essential) (separated : A.SeparatesVisits) :
    (A.quotient (A.global_of_local essential.local_consistency) separated).eulerDefect =
      H.eulerDefect := by
  have edges := A.edgeIncidence.card_components_add_edges essential.edgeForest
  have vertices := A.vertexIncidence.card_components_add_edges essential.vertexForest
  change Nat.card A.EdgeComponent + Nat.card (Lit H.E') = Nat.card A.Open + Nat.card A.Closed at edges
  change Nat.card A.VertexComponent + Nat.card (Lit H.E') = Nat.card H.V + Nat.card A.Closed at vertices
  rw [A.card_edgeComponents, Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool, Nat.card_congr A.openClosed] at edges
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at vertices
  change (Nat.card A.PositiveEdge : ℤ) - Nat.card A.VertexComponent =
    (Nat.card H.E' : ℤ) - Nat.card H.V
  omega

variable [Fintype I]

theorem quotient_phase_count (global : A.Global) (separated : A.SeparatesVisits) (t : Tag w) :
    Nat.card {v : (A.quotient global separated).V //
      t ∈ (A.quotient global separated).used v} = Nat.card {v : H.V // t ∈ H.used v} :=
  ((A.projection global separated).phase_count t).symm

end WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.Origami

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.Origami.quotient_eulerDefect
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.Origami.quotient_phase_count
