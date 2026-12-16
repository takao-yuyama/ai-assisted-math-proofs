import WellNestedWordProblem.FiniteCyclicHierarchy.ResolutionReverse
import WellNestedWordProblem.FiniteCyclicHierarchy.ConeCenter
import WellNestedWordProblem.FiniteCyclicHierarchy.StepTransfer

/-! Read the image of a minimal family of successive faces at a common
point of its spokes. Its degenerate triangles can be deleted, leaving
a nonempty successor-closed family in a single resolution piece. -/

namespace WellNestedWordProblem.FiniteCyclicHierarchy.Placement

open WellNestedWordProblem.FiniteCyclicHierarchy.StablePairs
open WellNestedWordProblem.FiniteCyclicHierarchy.Complex.LocalResolution (tag port ports_same_source ports_of_same_tag vertexTag vertexTag_port)
variable {G : Type} [Group G] {P : ActionComplex G} {S : ResolutionTree G} (L : Placement P S)
variable (faces : Nonempty P.Face) (u : L.Node) (ordinary : ¬ S.special u.fst)

local instance instMulActionV_wNCyclicHierarchyResolutionAdvance : MulAction G P.V := P.action
local instance instMulActionFace_wNCyclicHierarchyResolutionAdvance : MulAction G P.Face := P.faceAction
local instance instMulActionV_wNCyclicHierarchyResolutionAdvance_1 : MulAction G S.V := S.vertexAction
noncomputable local instance instMulActionSubtypeMemSubgroupChildStabOrderedFaceElemLocalVertexFstVConnectedComponentGraphLocalComplexChildVertexChildComplex_wNCyclicHierarchyResolutionAdvance : MulAction (L.ChildStab faces u) (L.childComplex u).OrderedFace :=
  let _ := L.childAction faces u
  (L.childComplex u).faceAction (L.child_preserves faces u)

private theorem port_congr {m : S.V} {x y a b : P.V} (left : x = a) (right : y = b)
    (e : P.complex.graph.Adj x y) (h : P.complex.graph.Adj a b)
    (diff : tag (L.branch m) x ≠ tag (L.branch m) y)
    (diff' : tag (L.branch m) a ≠ tag (L.branch m) b) :
    port P.complex (L.branch m) e diff = port P.complex (L.branch m) h diff' := by
  subst a
  subst b
  rfl

theorem resolutionFaceTransfer_advances
    (card : Nat.card (L.resolutionChild faces u ordinary).Orbits = Nat.card P.Orbits) :
    FaceTransfer.AdvancesInCopy (P := P) (Q := L.resolutionChild faces u ordinary)
      (L.resolutionFaceTransfer faces u) := by
  classical
  intro W minimal
  obtain ⟨m, between, pivot, inW, survives⟩ := L.exists_cone_center minimal
  let F := L.resolutionFaceTransfer faces u
  let near (p : P.Face) (hp : p ∈ W) :=
    L.distinct_tags_of_between (P.complex.side p.property).ne (between p hp).1
  let far (p : P.Face) (hp : p ∈ W) :=
    L.distinct_tags_of_between (P.complex.side (P.complex.rotate (P.complex.rotate p.property))).ne.symm
      (between p hp).2
  let middle (p : P.Face) (hp : p ∈ W) : L.LocalVertex m :=
    port P.complex (L.branch m) (P.complex.side p.property) (near p hp)
  let entry (p : P.Face) (hp : p ∈ W) : L.LocalVertex m :=
    port P.complex (L.branch m) (P.complex.side p.property).symm (near p hp).symm
  let exit (p : P.Face) (hp : p ∈ W) : L.LocalVertex m :=
    port P.complex (L.branch m) (P.complex.side (P.complex.rotate (P.complex.rotate p.property))) (far p hp).symm
  let src (p : P.Face) := if hp : p ∈ W then entry p hp else middle pivot inW
  let dst (p : P.Face) := if hp : p ∈ W then exit p hp else middle pivot inW
  have src_eq (p : P.Face) (hp : p ∈ W) : src p = entry p hp := dif_pos hp
  have dst_eq (p : P.Face) (hp : p ∈ W) : dst p = exit p hp := dif_pos hp
  have middle_eq : ∀ p ∈ W, ∀ hp : p ∈ W, middle p hp = middle pivot inW := by
    have all := minimal.propagate (fun p => ∀ hp : p ∈ W, middle p hp = middle pivot inW)
      ⟨pivot, inW, fun _ => rfl⟩ (by
        intro p hp pp
        obtain ⟨q, hq, next⟩ := minimal.live.2 p hp
        refine ⟨q, hq, next, fun _ => ?_⟩
        have common := L.port_congr next.1 next.2.1
          (P.complex.side (P.complex.rotate (P.complex.rotate p.property))).symm
          (P.complex.side q.property) (far p hp) (near q hq)
        exact common.symm.trans ((ports_same_source P.complex (L.branch m)
          p.property (near p hp) (far p hp)).symm.trans (pp hp)))
    exact all
  have glueSource (p : P.Face) (hp : p ∈ W) (q : P.Face) (hq : q ∈ W)
      (step : P.complex.FollowsFace p q) : dst p = src q := by
    rw [dst_eq p hp, src_eq q hq]
    exact L.port_congr step.2.1 step.1 _ _ _ _
  have active_iff (p : P.Face) (hp : p ∈ W) :
      src p ≠ dst p ↔ tag (L.branch m) p.val.2.1 ≠ tag (L.branch m) p.val.2.2 := by
    rw [src_eq p hp, dst_eq p hp]
    exact ⟨fun neq same => neq (ports_of_same_tag P.complex (L.branch m)
      p.property (near p hp) (far p hp) same), fun neq same => neq
      ((vertexTag_port P.complex (L.branch m) _ _).symm.trans
        ((congrArg (vertexTag P.complex (L.branch m)) same).trans
          (vertexTag_port P.complex (L.branch m) _ _)))⟩
  let distinct (p : P.Face) (hp : p ∈ W) (active : src p ≠ dst p) : L.DistinctTags m p :=
    ⟨near p hp, (active_iff p hp).mp active, (far p hp).symm⟩
  have pivotActive := (active_iff pivot inW).mpr survives
  have node_eq (p : P.Face) (hp : p ∈ W) (active : src p ≠ dst p) :
      L.faceNode p = L.faceNode pivot := by
    exact (L.faceNode_eq_at p (distinct p hp active)).trans
      ((congrArg (L.nodeAt m) (middle_eq p hp hp)).trans
        (L.faceNode_eq_at pivot (distinct pivot inW pivotActive)).symm)
  obtain ⟨g, pivotAt⟩ := F.covers_orbits (P := P) (Q := L.resolutionChild faces u ordinary) card pivot
  have eligible (p : P.Face) (hp : p ∈ W) (active : src p ≠ dst p) : g • p ∈ F.eligible := by
    change L.faceNode (g • p) = u
    change L.faceNode (g • pivot) = u at pivotAt
    rw [L.faceNode_move, node_eq p hp active, ← L.faceNode_move]
    exact pivotAt
  let moved (p : P.Face) (hp : p ∈ W) (active : src p ≠ dst p) : F.eligible :=
    ⟨g • p, eligible p hp active⟩
  have coordinates (p : P.Face) (hp : p ∈ W) (active : src p ≠ dst p) :
      let f := F.image (moved p hp active)
      L.pack u f.val.1 = L.moveSite g ⟨m, middle p hp⟩ ∧
      L.pack u f.val.2.1 = L.moveSite g ⟨m, entry p hp⟩ ∧
      L.pack u f.val.2.2 = L.moveSite g ⟨m, exit p hp⟩ := by
    let diff := distinct p hp active
    have d : L.DistinctTags (g • m) (g • p) :=
      ⟨L.tag_move_different g diff.1, L.tag_move_different g diff.2.1, L.tag_move_different g diff.2.2⟩
    obtain ⟨x, y, z⟩ := L.resolutionFaceTransfer_coords faces u (moved p hp active) d
    exact ⟨x.trans (congrArg (Sigma.mk _) (L.moveLocal_port g (P.complex.side p.property) diff.1)).symm,
      y.trans ((congrArg (Sigma.mk _) (L.faceAt_second_radial (g • p) d)).trans
        (congrArg (Sigma.mk _) (L.moveLocal_port g (P.complex.side p.property).symm diff.1.symm)).symm),
      z.trans (congrArg (Sigma.mk _) (L.moveLocal_port g
        (P.complex.side (P.complex.rotate (P.complex.rotate p.property))) diff.2.2)).symm⟩
  have glue (p : P.Face) (hp : p ∈ W) (q : P.Face) (hq : q ∈ W)
      (active : src p ≠ dst p) (active' : src q ≠ dst q) (joins : dst p = src q) :
      F.followsAfter (P := P) (Q := L.resolutionChild faces u ordinary) g p q := by
    let a := moved p hp active
    let b := moved q hq active'
    obtain ⟨ax, ay, az⟩ := coordinates p hp active
    obtain ⟨bx, by', bz⟩ := coordinates q hq active'
    have center : (F.image a).val.1 = (F.image b).val.1 := L.pack_injective u
      (ax.trans ((congrArg (fun v : L.LocalVertex m => L.moveSite g ⟨m, v⟩)
        ((middle_eq p hp hp).trans (middle_eq q hq hq).symm)).trans bx.symm))
    have edge : (F.image a).val.2.2 = (F.image b).val.2.1 := L.pack_injective u
      (az.trans ((congrArg (fun v : L.LocalVertex m => L.moveSite g ⟨m, v⟩)
        ((dst_eq p hp).symm.trans (joins.trans (src_eq q hq)))).trans by'.symm))
    refine ⟨a.property, b.property, center, edge, fun back => ?_⟩
    have imageEq : (L.childComplex u).swapLastFace (F.image a) = F.image b :=
      Subtype.ext (Prod.ext center (Prod.ext edge back))
    have original := congrArg Subtype.val
      ((F.image_bijective (P := P) (Q := L.resolutionChild faces u ordinary) card).injective
        ((L.transfer_reverse faces u a).trans imageEq))
    have same : P.complex.swapLastFace p = q := by
      have movedEq : g • P.complex.swapLastFace p = g • q := original
      simpa only [inv_smul_smul] using congrArg (g⁻¹ • ·) movedEq
    exact Complex.no_rim_reverse minimal hp hq
      (congrArg (fun t : P.Face => t.val.2.1) same) (congrArg (fun t : P.Face => t.val.2.2) same)
  obtain ⟨U, sub, live, keep⟩ := minimal.compress src dst glueSource ⟨pivot, inW, pivotActive⟩ glue
  exact ⟨U, sub, g, live, keep⟩

end WellNestedWordProblem.FiniteCyclicHierarchy.Placement

#print axioms WellNestedWordProblem.FiniteCyclicHierarchy.Placement.resolutionFaceTransfer_advances
