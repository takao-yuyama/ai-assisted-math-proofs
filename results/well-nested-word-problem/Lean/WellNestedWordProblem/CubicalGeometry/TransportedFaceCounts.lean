import WellNestedWordProblem.CubicalGeometry.VertexSheetColorCoordinates

/-! The gluing equations at orbit representatives transport to
the actual incident faces of any vertices. A face event at a
vertex is the pullback, by its transporter, of the same event
in the invariant colour law. -/
namespace WellNestedWordProblem.CubicalGeometry.WallColoring

open WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling MeasureTheory
open scoped Classical
noncomputable section

variable {Q V Z U : Type} [Group Q] [MulAction Q V] [MulAction Q Z]
variable (N : Z→Finset Z) (k : ℕ) (facets : V→Finset Z)
variable (paint : Orbit Q V→U→Z→Fin (k+1))
variable (moves : ∀ (g : Q) a b,b∈N a ↔ g • b∈N (g • a))
variable (facetMoves : ∀ (g : Q) v z,z∈facets v → g • z∈facets (g • v))

include moves facetMoves in
theorem transported_sheet_face_count [Countable Z]
    (μ : ProbabilityMeasure (Z→Fin (k+1)))
    (invariant : ∀ g : Q,μ.map (InvariantGraphColoring.permute (MulAction.toPerm g))=μ)
    (balanced : ∀ (i j : Orbit Q V)
      (S : Finset (ChamberType N k (facets i.out))) (T : Finset (ChamberType N k (facets j.out))),
      μ.toMeasure ((chamberType N k (facets i.out)) ⁻¹' (S:Set _))=
        μ.toMeasure ((chamberType N k (facets j.out)) ⁻¹' (T:Set _)) →
      Nat.card {s : U // chamberType N k (facets i.out) (paint i s)∈S} =
        Nat.card {s : U // chamberType N k (facets j.out) (paint j s)∈T})
    (x y : V) (z : Z) (atX : z∈facets x) (atY : z∈facets y) (t : WallType N k z (k+1)) :
    Nat.card {s : U // wallType N k z (transportedSheetPaint k paint (x,s))=t} =
      Nat.card {s : U // wallType N k z (transportedSheetPaint k paint (y,s))=t} := by
  classical
  let f (v : V) : Z≃Z := MulAction.toPerm (vertexTransport Q v)⁻¹
  have base (v : V) (incident : z∈facets v) : f v z∈facets (vertexClass Q v).out := by
    have eq : (vertexTransport Q v)⁻¹ • v=(vertexClass Q v).out :=
      (congrArg ((vertexTransport Q v)⁻¹ • ·) (vertex_transport_smul Q v).symm).trans (inv_smul_smul _ _)
    exact eq ▸ facetMoves (vertexTransport Q v)⁻¹ v z incident
  let event (v : V) (incident : z∈facets v) :=
    (Finset.univ : Finset (ChamberType N k (facets (vertexClass Q v).out))).filter fun a=>
      wallTypePull N k (f v) (moves (vertexTransport Q v)⁻¹) z (a ⟨f v z,base v incident⟩)=t
  let global : Set (Z→Fin (k+1)) := wallType N k z ⁻¹' {t}
  have eventReads (v : V) (incident : z∈facets v) (c : Z→Fin (k+1)) :
      chamberType N k (facets (vertexClass Q v).out) c∈event v incident ↔
      wallType N k z (InvariantGraphColoring.permute (f v) c)=t := by
    simp only [event,Finset.mem_filter,Finset.mem_univ,true_and]
    rfl
  have masses (v : V) (incident : z∈facets v) :
      μ.toMeasure (chamberType N k (facets (vertexClass Q v).out) ⁻¹' (event v incident:Set _)) =
        μ.toMeasure global := by
    have read : chamberType N k (facets (vertexClass Q v).out) ⁻¹' (event v incident:Set _) =
        (InvariantGraphColoring.permute (f v)) ⁻¹' global := Set.ext (fun c=>eventReads v incident c)
    have measurable : MeasurableSet global := (wallType_clopen N k z t).2.measurableSet
    rw [read,←Measure.map_apply (InvariantGraphColoring.permute_continuous (f v)).measurable measurable]
    change (μ.map (InvariantGraphColoring.permute (f v))).toMeasure global=μ.toMeasure global
    rw [invariant (vertexTransport Q v)⁻¹]
  let fibres (v : V) (incident : z∈facets v) :
      {s : U // wallType N k z (transportedSheetPaint k paint (v,s))=t} ≃
      {s : U // chamberType N k (facets (vertexClass Q v).out) (paint (vertexClass Q v) s)∈event v incident} :=
    Equiv.subtypeEquiv (Equiv.refl U) (fun s=>(eventReads v incident (paint (vertexClass Q v) s)).symm)
  rw [Nat.card_congr (fibres x atX),Nat.card_congr (fibres y atY)]
  exact balanced _ _ _ _ ((masses x atX).trans (masses y atY).symm)

end
end WellNestedWordProblem.CubicalGeometry.WallColoring

#print axioms WellNestedWordProblem.CubicalGeometry.WallColoring.transported_sheet_face_count
