import WellNestedWordProblem.CubicalGeometry.ChamberTypeTransport
import WellNestedWordProblem.MalnormalSpecialQuotients.VertexSheetCoordinates

/-! Move the coloured sheets at orbit representatives to every
vertex with the stabilizer cocycle. The action respects the
descending type on each incident direction. -/
namespace WellNestedWordProblem.CubicalGeometry.WallColoring

open WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling
noncomputable section

variable {Q V Z U : Type} [Group Q] [MulAction Q V] [MulAction Q Z]
variable (N : Z→Finset Z) (k : ℕ) (facets : V→Finset Z)
variable (ρ : ∀ i : Orbit Q V,MulAction.stabilizer Q i.out→*Equiv.Perm U)
variable (paint : Orbit Q V→U→Z→Fin (k+1))

def transportedSheetPaint (x : V×U) (z : Z) : Fin (k+1) :=
  paint (vertexClass Q x.1) x.2 ((vertexTransport Q x.1)⁻¹ • z)

theorem transported_sheet_paint_proper
    (moves : ∀ (g : Q) a b,b∈N a ↔ g • b∈N (g • a))
    (legal : ∀ i s a b,b∈N a → paint i s a≠paint i s b)
    (x : V×U) (a b : Z) (near : b∈N a) :
    transportedSheetPaint k paint x a≠transportedSheetPaint k paint x b :=
  legal _ _ _ _ ((moves (vertexTransport Q x.1)⁻¹ _ _).mp near)

private theorem anchor_type_moves_across_equality
    (atAnchor : ∀ i (g : MulAction.stabilizer Q i.out) s,
      chamberType N k (facets i.out) (paint i (ρ i g s))=
      chamberType N k (facets i.out) (fun a=>paint i s (g.val⁻¹ • a)))
    {i j : Orbit Q V} (equal : j=i) (h : MulAction.stabilizer Q i.out)
    (s : U) (z : facets j.out) :
    Same N k (paint j (ρ i h s)) (fun a=>paint i s (h.val⁻¹ • a)) z.val := by
  subst j
  exact (same_iff N k z.val _ _).mp (congrFun (atAnchor i h s) z)

theorem transported_sheet_paint_type_moves
    (moves : ∀ (g : Q) a b,b∈N a ↔ g • b∈N (g • a))
    (facetMoves : ∀ (g : Q) v z,z∈facets v → g • z∈facets (g • v))
    (atAnchor : ∀ i (g : MulAction.stabilizer Q i.out) s,
      chamberType N k (facets i.out) (paint i (ρ i g s))=
      chamberType N k (facets i.out) (fun a=>paint i s (g.val⁻¹ • a)))
    (g : Q) (v : V) (s : U) (z : Z) (incident : z∈facets (g • v)) :
    Same N k (transportedSheetPaint k paint (g • v,(vertexSheetAction ρ g v : Equiv.Perm U) s))
      (fun a=>transportedSheetPaint k paint (v,s) (g⁻¹ • a)) z := by
  let w := g • v
  let a := vertexTransport Q v
  let b := vertexTransport Q w
  let h := vertexCocycle Q g v
  have fixed : b⁻¹ • w=(vertexClass Q w).out := by
    exact (congrArg (b⁻¹ • ·) (vertex_transport_smul Q w).symm).trans (inv_smul_smul b _)
  have near : b⁻¹ • z∈facets (vertexClass Q w).out := fixed ▸ facetMoves b⁻¹ w z incident
  have aligned := anchor_type_moves_across_equality N k facets ρ paint atAnchor (vertex_class_smul Q g v)
    h s ⟨b⁻¹ • z,near⟩
  have actor : h.val⁻¹*b⁻¹=a⁻¹*g⁻¹ := by
    change (b⁻¹*g*a)⁻¹*b⁻¹=a⁻¹*g⁻¹
    group
  have reads (y : Z) : h.val⁻¹ • (b⁻¹ • y)=a⁻¹ • (g⁻¹ • y) := by rw [←mul_smul,actor,mul_smul]
  have transported := (same_natural N (MulAction.toPerm b⁻¹) (moves b⁻¹) k z
    (paint (vertexClass Q w) (ρ (vertexClass Q v) h s))
    (fun y=>paint (vertexClass Q v) s (h.val⁻¹ • y))).mpr aligned
  change Same N k (fun y=>paint (vertexClass Q w) (ρ (vertexClass Q v) h s) (b⁻¹ • y))
     (fun y=>paint (vertexClass Q v) s (h.val⁻¹ • (b⁻¹ • y))) z at transported
  change Same N k (fun y=>paint (vertexClass Q w) (ρ (vertexClass Q v) h s) (b⁻¹ • y))
    (fun y=>paint (vertexClass Q v) s (a⁻¹ • (g⁻¹ • y))) z
  simpa only [reads] using transported

theorem transported_sheet_action_is_free
    (free : ∀ i g s,ρ i g s=s → g=1)
    {g : Q} {v : V} (fixed : g • v=v) (s : U) (loop : vertexSheetAction ρ g v s=s) : g=1 := by
  have h := free (vertexClass Q v) (vertexCocycle Q g v) s loop
  have underlying : (vertexCocycle Q g v).val=1 := congrArg Subtype.val h
  rw [vertex_cocycle_of_fixed fixed] at underlying
  calc
    g = vertexTransport Q v*((vertexTransport Q v)⁻¹*g*vertexTransport Q v)*(vertexTransport Q v)⁻¹ := by group
    _ = 1 := by rw [underlying]; simp

end
end WellNestedWordProblem.CubicalGeometry.WallColoring

#print axioms WellNestedWordProblem.CubicalGeometry.WallColoring.transported_sheet_paint_type_moves
#print axioms WellNestedWordProblem.CubicalGeometry.WallColoring.transported_sheet_action_is_free
