import WellNestedWordProblem.MalnormalSpecialQuotients.TreeCoverAction
import WellNestedWordProblem.MalnormalSpecialQuotients.FilledCoverIntersections

/-! The inverse image of a filled vertex or edge group in the
restricted action is its original subgroup image intersected with the cover. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.Cover

variable {G A V : Type} [Group G] [Group A]
variable (H : Subgroup G) (π : G →* A) (M : Subgroup A)
variable [MulAction H V] [MulAction (H.map π) (TreeFilling.Orbit (π.subgroupMap H).ker V)]

theorem map_subgroupMap_image (K : Subgroup H) :
    (K.map (π.subgroupMap H)).map (H.map π).subtype = (K.map H.subtype).map π := by
  rw [Subgroup.map_map,Subgroup.map_map]
  rfl

theorem restricted_filled_vertex_image (u : V)
    (preserve : (MulAction.stabilizer H u).map (π.subgroupMap H) =
      MulAction.stabilizer (H.map π) (TreeFilling.vertex (π.subgroupMap H).ker u)) :
    letI := intersectionAction (V := TreeFilling.Orbit (π.subgroupMap H).ker V) M (H.map π)
    let R := (H.map π).subgroupOf M
    (MulAction.stabilizer R (TreeFilling.vertex (π.subgroupMap H).ker u)).map R.subtype =
      (((MulAction.stabilizer H u).map H.subtype).map π).subgroupOf M := by
  let _ := intersectionAction (V := TreeFilling.Orbit (π.subgroupMap H).ker V) M (H.map π)
  have eq := (intersection_stabilizer M (H.map π) (TreeFilling.vertex (π.subgroupMap H).ker u)).trans
    (congrArg (fun K : Subgroup (H.map π) => (K.map (H.map π).subtype).subgroupOf M) preserve.symm)
  exact eq.trans (congrArg (fun K : Subgroup A => K.subgroupOf M) (map_subgroupMap_image H π _))

theorem restricted_filled_edge_image (u v : V)
    (preserve : (MulAction.stabilizer H u ⊓ MulAction.stabilizer H v).map (π.subgroupMap H) =
      MulAction.stabilizer (H.map π) (TreeFilling.vertex (π.subgroupMap H).ker u) ⊓
        MulAction.stabilizer (H.map π) (TreeFilling.vertex (π.subgroupMap H).ker v)) :
    letI := intersectionAction (V := TreeFilling.Orbit (π.subgroupMap H).ker V) M (H.map π)
    let R := (H.map π).subgroupOf M
    (MulAction.stabilizer R (TreeFilling.vertex (π.subgroupMap H).ker u) ⊓
      MulAction.stabilizer R (TreeFilling.vertex (π.subgroupMap H).ker v)).map R.subtype =
      (((MulAction.stabilizer H u ⊓ MulAction.stabilizer H v).map H.subtype).map π).subgroupOf M := by
  let _ := intersectionAction (V := TreeFilling.Orbit (π.subgroupMap H).ker V) M (H.map π)
  have eq := (intersection_edge_stabilizer M (H.map π)
      (TreeFilling.vertex (π.subgroupMap H).ker u) (TreeFilling.vertex (π.subgroupMap H).ker v)).trans
    (congrArg (fun K : Subgroup (H.map π) => (K.map (H.map π).subtype).subgroupOf M) preserve.symm)
  exact eq.trans (congrArg (fun K : Subgroup A => K.subgroupOf M) (map_subgroupMap_image H π _))

end WellNestedWordProblem.MalnormalSpecialQuotients.Cover

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.Cover.restricted_filled_vertex_image
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.Cover.restricted_filled_edge_image
