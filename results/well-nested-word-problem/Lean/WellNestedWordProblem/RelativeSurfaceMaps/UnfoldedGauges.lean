import WellNestedWordProblem.RelativeSurfaceMaps.UnfoldedPaths

/-! A change of vertex gauges makes the labels of the duplicated
edges agree. The fold can then be read with the descended labels. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph

open WellNestedWordProblem.GraphPair WellNestedWordProblem.GraphPair.Whitehead
open WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Spanning

variable {I E : Type} {w : Multiword I E} {G : PeripheralGraph w}
variable {V X K : Type} [Group K] {src dst : X → V}

/-- Change the values of oriented edges by the gauges at their ends. -/
def gauged (src dst : X → V) (mark : V → K) (label : X → K) (e : X) : K :=
  mark (src e) * label e * (mark (dst e))⁻¹

theorem gauged_lit (mark : V → K) (label : X → K) (d : Lit X) :
    lit (gauged src dst mark label) d =
      mark (initialEnd src dst d) * lit label d * (mark (initialEnd src dst (flip d)))⁻¹ := by
  rcases d with ⟨e,b⟩
  cases b
  · change (mark (src e) * label e * (mark (dst e))⁻¹)⁻¹ =
      mark (dst e) * (label e)⁻¹ * (mark (src e))⁻¹
    group
  · rfl

theorem gauged_value (mark : V → K) (label : X → K)
    {u v : V} {p : Word X} (walk : Trace src dst u p v) :
    value (gauged src dst mark label) p = mark u * value label p * (mark v)⁻¹ := by
  induction walk with
  | nil u => simp
  | cons d p v rest ih =>
    rw [val_cons,val_cons,gauged_lit,ih]
    group

namespace TurnPartition

variable {a : Lit G.E'} (C : TurnPartition G a)

def splitGauge (a : Lit G.E') (label : Option G.E' → K) : Option G.V → K
  | none => lit label (some a.1,a.2) * (lit label (none,a.2))⁻¹
  | some _ => 1

noncomputable def descendLabels (label : Option G.E' → K) (e : G.E') : K :=
  gauged C.source C.target (splitGauge a label) label (some e)

theorem copies_agree (label : Option G.E' → K) :
    gauged C.source C.target (splitGauge a label) label none =
      gauged C.source C.target (splitGauge a label) label (some a.1) := by
  obtain ⟨newEnd,oldEnd,common⟩ := C.fold_ends
  change initialEnd C.source C.target (none,a.2) = none at newEnd
  change initialEnd C.source C.target (some a.1,a.2) = some (G.splitSite a) at oldEnd
  change initialEnd C.source C.target (flip (none,a.2)) =
    initialEnd C.source C.target (flip (some a.1,a.2)) at common
  let adjusted := gauged C.source C.target (splitGauge a label) label
  have directed : lit adjusted (none,a.2) = lit adjusted (some a.1,a.2) := by
    change lit (gauged C.source C.target (splitGauge a label) label) (none,a.2) =
      lit (gauged C.source C.target (splitGauge a label) label) (some a.1,a.2)
    rw [gauged_lit,gauged_lit,newEnd,oldEnd,common]
    simp only [splitGauge,one_mul]
    group
  exact (signed_twice a.2 (adjusted none)).symm.trans
    ((congrArg (signed a.2) directed).trans (signed_twice a.2 (adjusted (some a.1))))

theorem descended_value (label : Option G.E' → K) {u v : Option G.V} {p : Word (Option G.E')}
    (walk : Trace C.source C.target u p v) :
    value (C.descendLabels label ∘ forgetEdge a) p =
      splitGauge a label u * value label p * (splitGauge a label v)⁻¹ := by
  have labels : C.descendLabels label ∘ forgetEdge a =
      gauged C.source C.target (splitGauge a label) label := by
    funext e
    rcases e with _ | e
    · exact (C.copies_agree label).symm
    · rfl
  rw [labels]
  exact gauged_value _ _ walk

end TurnPartition
end WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.TurnPartition.descended_value
