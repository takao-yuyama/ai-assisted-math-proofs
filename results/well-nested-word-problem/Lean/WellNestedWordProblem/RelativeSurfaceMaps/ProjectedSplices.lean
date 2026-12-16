import WellNestedWordProblem.RelativeSurfaceMaps.ProjectedPieces

/-! The splices over a folded edge match the two ends of each actual
upstairs edge. Peripheral flags follow the same upstairs edge. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.Projection

open WellNestedWordProblem.GraphPair WellNestedWordProblem.GraphPair.Whitehead
open WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Spanning

variable {I E : Type} [Fintype I] {w : Multiword I E} {H G : PeripheralGraph w}
variable (P : Projection H G)

theorem fiber_dart_projects (folded : Folded G.src G.dst G.label) (a : Lit G.E')
    (x : (P.fiberPiece (initialEnd G.src G.dst a)).Germs (G.dartLabel a)) :
    P.dartMap x.val.val = a :=
  G.folded_dart_eq folded ((P.origin x.val.val).symm.trans x.val.property.1)
    ((P.dart_label x.val.val).trans x.property)

private def reverseGerm (folded : Folded G.src G.dst G.label)
    (a b : Lit G.E') (mate : b = flip a)
    (x : (P.fiberPiece (initialEnd G.src G.dst a)).Germs (G.dartLabel a)) :
    (P.fiberPiece (initialEnd G.src G.dst b)).Germs (G.dartLabel b) := by
  have along : P.dartMap (flip x.val.val) = b :=
    (P.dartMap_flip _).trans ((congrArg (fun a : Lit G.E' => flip a) (P.fiber_dart_projects folded a x)).trans
      mate.symm)
  exact ⟨⟨flip x.val.val,(P.origin _).trans (congrArg (initialEnd G.src G.dst) along),x.val.property.2⟩,
    (P.dart_label _).symm.trans (congrArg G.dartLabel along)⟩

/-- The gluing along the folded dart is the simultaneous reversal of
the physical darts above it. -/
noncomputable def fiberSplice (folded : Folded G.src G.dst G.label) (a : Lit G.E') :
    LocalPiece.Splice (P.fiberPiece (initialEnd G.src G.dst a))
      (P.fiberPiece (initialEnd G.src G.dst (flip a))) (G.dartLabel a) := by
  let u := initialEnd G.src G.dst a
  let v := initialEnd G.src G.dst (flip a)
  let turn := P.reverseGerm folded a (flip a) rfl
  let back := P.reverseGerm folded (flip a) a (opposite_twice a).symm
  refine ⟨⟨turn,back,fun x => ?_,fun y => ?_⟩,G.passes folded a,?_⟩
  · exact Subtype.ext (Subtype.ext (opposite_twice _))
  · exact Subtype.ext (Subtype.ext (opposite_twice _))
  intro f read
  let before := P.liftFlag u f
  let across := cross H.next before
  let q : Active (G.used v) :=
    ⟨cross (cyclicNext w) f.val,(G.passes folded a _ read).mp f.property⟩
  have hit : P.dartMap (H.flagDart before) = a :=
    P.fiber_dart_projects folded a ((P.fiberPiece u).incident (G.dartLabel a) f read)
  have crosses : P.dartMap (H.flagDart across) = flip a :=
    (congrArg P.dartMap (H.flag_cross before)).trans
      ((P.dartMap_flip _).trans (congrArg (fun d : Lit G.E' => flip d) hit))
  have site : P.vertexMap (H.vertex across.1) = v :=
    (congrArg P.vertexMap (H.flag_origin across)).symm.trans
      ((P.origin _).trans (congrArg (initialEnd G.src G.dst) crosses))
  have phase : (H.phase across.1,across.2) = q.val :=
    (H.phase_cross before).trans (congrArg (cross (cyclicNext w)) (P.liftFlag_phase u f))
  apply Subtype.ext
  change flip (H.flagDart before) = H.flagDart (P.liftFlag v q)
  rw [P.liftFlag_eq q across site phase]
  exact (H.flag_cross before).symm

noncomputable def fiberCrossing (folded : Folded G.src G.dst G.label) (e : E)
    (v : {v : G.V // Displayed.occupied (P.fiberPiece) v e true}) :
    LocalPiece.Splice (P.fiberPiece v.val) (P.fiberPiece ((G.crossing folded e) v).val) (e,true) := by
  let a := (G.endpointsLabel folded e true).symm v
  have site : G.src a.val.val = v.val :=
    congrArg Subtype.val ((G.endpointsLabel folded e true).apply_symm_apply v)
  change LocalPiece.Splice (P.fiberPiece v.val) (P.fiberPiece (G.dst a.val.val)) (e,true)
  rw [← site]
  let spliceType (j : E) := LocalPiece.Splice (P.fiberPiece (G.src a.val.val))
    (P.fiberPiece (G.dst a.val.val)) (j,true)
  exact Eq.mp (congrArg spliceType a.property) (P.fiberSplice folded (a.val.val,true))

end WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.Projection

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.Projection.fiber_dart_projects
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.Projection.fiberSplice
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralGraph.Projection.fiberCrossing
