import WellNestedWordProblem.RelativeSurfaceMaps.InducedVertexBlock
import WellNestedWordProblem.RelativeSurfaceMaps.ProjectedSplices

/-! Opposite ports of induced vertex blocks agree across the actual
edge of the origami quotient. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.VertexBlock

open WellNestedWordProblem.GraphPair WellNestedWordProblem.GraphPair.Whitehead

variable {I E : Type} {w : Multiword I E}

abbrev PortFlags (B : VertexBlock w) (g : Direction E) :=
  {f : Active B.phases // turnGerm (cyclicNext w) (cyclicDir w) f.val = g}

/-- A port match keeps the physical dart partition and interchanges
the two origami partitions under reversal. -/
structure PortMatch (B C : VertexBlock w) (g : Direction E) where
  flags : B.PortFlags g ≃ C.PortFlags (opposite g)
  crosses : ∀ f, (flags f).val.val = cross (cyclicNext w) f.val.val
  dart_eq : ∀ f h, B.owner f.val = B.owner h.val ↔ C.owner (flags f).val = C.owner (flags h).val
  open_closed : ∀ f h, B.openClass (B.owner f.val) = B.openClass (B.owner h.val) ↔
    C.closedClass (C.owner (flags f).val) = C.closedClass (C.owner (flags h).val)
  closed_open : ∀ f h, B.closedClass (B.owner f.val) = B.closedClass (B.owner h.val) ↔
    C.openClass (C.owner (flags f).val) = C.openClass (C.owner (flags h).val)

end WellNestedWordProblem.RelativeSurfaceMaps.VertexBlock

namespace WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.Origami

open WellNestedWordProblem.GraphPair WellNestedWordProblem.GraphPair.Whitehead WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Spanning

variable {I E : Type} {w : Multiword I E} {H : PeripheralGraph w} (A : Origami H) [Fintype I]
variable (global : A.Global) (separated : A.SeparatesVisits)
variable (folded : Folded (A.quotient global separated).src (A.quotient global separated).dst
  (A.quotient global separated).label)

private abbrev start (a : Lit A.PositiveEdge) : A.VertexComponent :=
  initialEnd (A.quotient global separated).src (A.quotient global separated).dst a

private theorem blockOwner_cross (a : Lit A.PositiveEdge)
    (f : Active (A.blockPhases global separated (A.start global separated a)))
    (reads : turnGerm (cyclicNext w) (cyclicDir w) f.val = (A.quotient global separated).dartLabel a) :
    let next := cross (cyclicNext w) f.val
    let atNext := ((A.quotient global separated).passes folded a f.val reads).mp f.property
    (A.blockOwner global separated (A.start global separated (flip a)) ⟨next,atNext⟩).val =
      flip (A.blockOwner global separated (A.start global separated a) f).val := by
  let P := A.projection global separated
  let S := P.fiberSplice folded a
  exact (congrArg Subtype.val (S.lifted f reads)).symm

variable (essential : A.Essential) (read : H.EdgesRead)
variable (visited : ∀ u : H.V, ∃ s : H.Visit, H.vertex s = u)

/-- Across a physical quotient edge, the two induced ports have the
same flags and partitions, with open and closed classes reversed. -/
noncomputable def inducedBlockPortMatch (a : Lit A.PositiveEdge) :
    VertexBlock.PortMatch
      (A.inducedBlock global separated (A.start global separated a) essential folded read visited)
      (A.inducedBlock global separated (A.start global separated (flip a)) essential folded read visited)
      ((A.quotient global separated).dartLabel a) := by
  let Q := A.quotient global separated
  let u := A.start global separated a
  let v := A.start global separated (flip a)
  let B := A.inducedBlock global separated u essential folded read visited
  let C := A.inducedBlock global separated v essential folded read visited
  let g := Q.dartLabel a
  let eval := turnGerm (cyclicNext w) (cyclicDir w)
  change VertexBlock.PortMatch B C g
  let forward (f : B.PortFlags g) : C.PortFlags (opposite g) :=
    ⟨⟨cross (cyclicNext w) f.val.val,(Q.passes folded a f.val.val f.property).mp f.val.property⟩,
      (cross_germ (cyclicNext w) (cyclicDir w) f.val.val).trans (congrArg opposite f.property)⟩
  let back (f : C.PortFlags (opposite g)) : B.PortFlags g := by
    have reads : eval f.val.val = Q.dartLabel (flip a) := f.property.trans (Q.label_flip a).symm
    have used := (Q.passes folded (flip a) f.val.val reads).mp f.val.property
    have site : initialEnd Q.src Q.dst (flip (flip a)) = u :=
      congrArg (initialEnd Q.src Q.dst) (WellNestedWordProblem.SurfaceGraph.Polygon.flip_twice a)
    have backUsed : (cross (cyclicNext w) f.val.val).1 ∈ Q.used u := site ▸ used
    exact ⟨⟨cross (cyclicNext w) f.val.val,backUsed⟩,
      (cross_germ (cyclicNext w) (cyclicDir w) f.val.val).trans
        ((congrArg opposite f.property).trans (opposite_twice g))⟩
  let pairs : B.PortFlags g ≃ C.PortFlags (opposite g) :=
    ⟨forward,back,
      fun f => Subtype.ext (Subtype.ext (cross_cross (cyclicNext w) f.val.val)),
      fun f => Subtype.ext (Subtype.ext (cross_cross (cyclicNext w) f.val.val))⟩
  have physical (f : B.PortFlags g) :
      (C.owner (pairs f).val).val = flip (B.owner f.val).val :=
    A.blockOwner_cross global separated folded a f.val f.property
  refine ⟨pairs,fun _ => rfl,?_,?_,?_⟩
  · intro f h
    constructor
    · intro eq
      exact Subtype.ext ((physical f).trans
        ((congrArg WellNestedWordProblem.SurfaceGraph.Polygon.flip (congrArg Subtype.val eq)).trans (physical h).symm))
    · intro eq
      have rev := (physical f).symm.trans ((congrArg Subtype.val eq).trans (physical h))
      exact Subtype.ext (by simpa only [flip_twice] using congrArg WellNestedWordProblem.SurfaceGraph.Polygon.flip rev)
  · intro f h
    have turn (k : B.PortFlags g) :
        (C.closedClass (C.owner (pairs k).val)).val = A.openClosed ((B.openClass (B.owner k.val)).val) :=
      congrArg A.closedClass (physical k)
    constructor
    · intro eq
      exact Subtype.ext ((turn f).trans ((congrArg (A.openClosed ∘ Subtype.val) eq).trans (turn h).symm))
    · intro eq
      exact Subtype.ext (A.openClosed.injective ((turn f).symm.trans ((congrArg Subtype.val eq).trans (turn h))))
  · intro f h
    have turn (k : B.PortFlags g) :
        (C.openClass (C.owner (pairs k).val)).val = A.openClosed.symm ((B.closedClass (B.owner k.val)).val) :=
      congrArg A.openClass (physical k)
    constructor
    · intro eq
      exact Subtype.ext ((turn f).trans ((congrArg (A.openClosed.symm ∘ Subtype.val) eq).trans (turn h).symm))
    · intro eq
      exact Subtype.ext (A.openClosed.symm.injective
        ((turn f).symm.trans ((congrArg Subtype.val eq).trans (turn h))))

end WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.Origami

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.Origami.inducedBlockPortMatch
