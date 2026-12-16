import WellNestedWordProblem.MalnormalSpecialQuotients.CompatibleMarkedOrbitBanks
import WellNestedWordProblem.MalnormalSpecialQuotients.OrientedEdgeMidpointWalls
import WellNestedWordProblem.MalnormalSpecialQuotients.QuasiconvexCosetCoreStabilizers

/-! The stabilizer of an oriented midpoint wall is the
corresponding translated trace of a marked vertex wall. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex
open WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling WellNestedWordProblem.CubicalGeometry.Depth
attribute [local instance] WNPlane.projectInstance Electric.Combing.toGroup
noncomputable section

set_option quotPrecheck false

variable {G V T : Type} [GroupLaw G] [MulAction G V] {ev : T→G}
variable {m : Marking ev} (n : ∀ i : Orbit G V,OrbitMarking m i) (u v : V)
local notation "D" => (edgeGroup G u v)
local notation "A" => (MulAction.stabilizer G (vertexClass G u).out)
local instance instGroupSubtypeMemSubgroupEdgeGroup_wNMSQTMarkedEdgeWallStabilizers : Group (edgeGroup G u v) :=
  @Electric.Combing.toGroup _ (@WNPlane.projectLaw _ (edgeGroup G u v).toGroup)
local instance instGroupSubtypeMemSubgroupStabilizerOutVertexClass_wNMSQTMarkedEdgeWallStabilizers : Group (MulAction.stabilizer G (vertexClass G u).out) :=
  @Electric.Combing.toGroup _ (@WNPlane.projectLaw _ (MulAction.stabilizer G (vertexClass G u).out).toGroup)
variable (E : CompatibleProperEdgeWalls (n (vertexClass G u)).marking
  (n (vertexClass G v)).marking (firstOrbitIncidence u v) (secondOrbitIncidence u v))

theorem marked_edge_wall_trace_in_ambient (j : E.Index) :
    (E.group j).map (D).subtype=(D)⊓
      ((E.left.stabilizing j).map (A).subtype).map (MulAut.conj (vertexTransport G u)).toMonoidHom := by
  let t := vertexTransport G u
  let f := firstOrbitIncidence (G:=G) u v
  have read (h : D) : (f h).val=t⁻¹*h.val*t := by
    change MulAut.conj t⁻¹ h.val=t⁻¹*h.val*t
    rw [MulAut.conj_apply,inv_inv]
  ext g
  constructor
  · rintro ⟨h,hk,rfl⟩
    refine ⟨h.property, (f h).val,⟨f h,?_ ,rfl⟩,?_⟩
    · change h∈(E.left.stabilizing j).comap (firstOrbitIncidence u v)
      rw [E.traceL]
      exact hk
    · change t*(f h).val*t⁻¹=h.val
      rw [read]
      group
  · rintro ⟨hg,w,⟨z,hz,rfl⟩,move⟩
    let h : D := ⟨g,hg⟩
    refine ⟨h,?_ ,rfl⟩
    have eq : f h=z := by
      apply Subtype.ext
      change t*z.val*t⁻¹=g at move
      rw [read,show h.val=g from rfl,←move]
      group
    have hit : h∈(E.left.stabilizing j).comap f := by
      change f h∈E.left.stabilizing j
      exact eq.symm ▸ hz
    exact E.traceL j ▸ hit

theorem marked_edge_wall_stabilizers_quasiconvex
    (C Q : ℕ) (hyp : Rips.FourPoint (wordDistance m) C) (edgeQC : IsQuasiconvex m (D) Q) :
    letI := cosetWallAction E.group
    letI := orientedEdgeWallAction (H:=D) (K:=CosetWall E.group)
    ∀ w : OrientedEdgeWall (CosetWall E.group),∃ R,SetConvex (wordDistance m)
      ((MulAction.stabilizer (D) w).map (D).subtype : Set G) R := by
  let _ := cosetWallAction E.group
  let _ := orientedEdgeWallAction (H:=D) (K:=CosetWall E.group)
  rintro ⟨⟨⟨j,y⟩,s⟩,t⟩
  rw [oriented_edge_wall_stabilizer]
  obtain ⟨a,rfl⟩ := Quotient.mk_surjective y
  have atBase (b : D) : (cosetWallAction E.group).smul b ⟨j,QuotientGroup.mk 1⟩=
      ⟨j,QuotientGroup.mk b⟩ := by
    change (⟨j,QuotientGroup.mk (b*1)⟩ : CosetWall E.group)=_
    rw [mul_one]
  change ∃ R,SetConvex (wordDistance m)
    ((MulAction.stabilizer (D) (⟨j,QuotientGroup.mk a⟩ : CosetWall E.group)).map (D).subtype : Set G) R
  have stabilize (z : CosetWall E.group) :
      MulAction.stabilizer (D) ((cosetWallAction E.group).smul a z)=
        (MulAction.stabilizer (D) z).map (MulAut.conj a).toMonoidHom :=
    MulAction.stabilizer_smul_eq_stabilizer_map_conj a z
  rw [←atBase,stabilize,coset_wall_stabilizer_at_base]
  have transport :
      ((E.group j).map (MulAut.conj a).toMonoidHom).map (D).subtype=
        ((E.group j).map (D).subtype).map (MulAut.conj a.val).toMonoidHom := by
    rw [Subgroup.map_map,Subgroup.map_map]
    rfl
  rw [transport]
  obtain ⟨M,atVert⟩ := (n (vertexClass G u)).quasiconvex_transfer _
    |>.mp (E.left.quasiconvex j)
  obtain ⟨J,translated⟩ := conjugate_convex m C hyp ((E.left.stabilizing j).map (A).subtype)
    (vertexTransport G u) atVert
  have qc : ∃ M,IsQuasiconvex m ((E.group j).map (D).subtype) M := by
    rw [marked_edge_wall_trace_in_ambient n u v E j]
    exact subgroup_intersection_quasiconvex m _ _ Q J edgeQC translated
  obtain ⟨R,hR⟩ := qc
  exact conjugate_convex m C hyp _ a.val hR

end
end WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls.marked_edge_wall_stabilizers_quasiconvex
