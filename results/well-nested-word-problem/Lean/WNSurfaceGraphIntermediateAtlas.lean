import WNSurfaceGraphIntermediateSpines
import WNSurfaceGraphMaximumPowers
namespace WellNestedWordProblem.GraphPair.Whitehead.Maximum
open WellNestedWordProblem.SurfaceGraph WellNestedWordProblem.SurfaceGraph.Ribbon WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Schreier WellNestedWordProblem.SurfaceGraph.Spanning
variable {I E H:Type} [Fintype I] [Fintype E] [Group H] {w:Multiword I E} (M:Realization w)
noncomputable abbrev foldedDiagram := (system w).middleDiagram M.gluing
variable (o:OrientedLinks (foldedDiagram M))

abbrev FoldedPieces := (system w).CoverComponent M.gluing o
abbrev FoldedBasis (p:FoldedPieces M o) := (system w).CoverAlphabet M.gluing o p
abbrev FoldedRims (p:FoldedPieces M o) :=
  Rims ((system w).fromSite M.gluing) ((system w).toSite M.gluing o) ((system w).atBoundary M.gluing o) p

noncomputable def rimWord (p:FoldedPieces M o) (j:FoldedRims M o p) : Word (FoldedBasis M o p) :=
  chart _ _ _ _ ((system w).paths_in_middle M.gluing o) p j

theorem rim_census (p:FoldedPieces M o) : Function.Bijective (letterAt (rimWord M o p)) :=
  chart_quadratic _ _ _ _ _ (Ribbon.quadratic (foldedDiagram M) o) p

noncomputable def intoRose (p:FoldedPieces M o) := (system w).chartHom M.gluing o p
theorem subgroup (p:FoldedPieces M o) : Function.Injective (intoRose M o p) :=
  (system w).chart_injective M.gluing o p

theorem projected_rim (p:FoldedPieces M o) (j:FoldedRims M o p) :
    let t:=facePort M j.val
    Conjugate (intoRose M o p (value FreeGroup.of (rimWord M o p j)))
      ((signed t.2 (value FreeGroup.of (w t.1)))^multiplicity M j.val) := by
  let B:=system w
  let f (v:B.MiddleEdge M.count×Bool):FreeGroup E:=FreeGroup.of v.1.1
  have one:=chart_value _ _ _ _ (B.paths_in_middle M.gluing o) p f j
  have eval: (intoRose M o p)∘FreeGroup.of=chartLabel _ _ p f := by
    funext i
    change FreeGroup.lift _ (FreeGroup.of i)=_
    rw [FreeGroup.lift_apply_of]; rfl
  rw [←val_map,eval]
  apply conjugate_trans one
  change Conjugate (value f (rows (step (foldedDiagram M)) (crossing (foldedDiagram M) o) j.val)) _
  rw [read_orbit]
  have label (q:Points M) : lit f (crossing (foldedDiagram M) o q)=lit FreeGroup.of (targetLabel w (down M q)) :=
    congrArg (lit FreeGroup.of) (B.middle_crossing M.gluing o q)
  rw [funext label]
  exact projected_value M FreeGroup.of j.val

#print axioms subgroup
#print axioms projected_rim
end WellNestedWordProblem.GraphPair.Whitehead.Maximum
