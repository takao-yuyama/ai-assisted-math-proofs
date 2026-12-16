import WellNestedWordProblem.MalnormalSpecialQuotients.CompatibleProperEdgeWalls
import WNGeometryTreeVertexQC
import WellNestedWordProblem.MalnormalSpecialQuotients.SingleEdgeAcylindricity

/-! Extract the marked incidence embeddings from the actual Bass–Serre
tree. The compatible wall banks apply directly to those embeddings. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

open MullerSchupp.CenterGeometry (Marking)
open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex
attribute [local instance] WNPlane.projectInstance Electric.Combing.toGroup
noncomputable section

variable {G V : Type} [GroupLaw G] [MulAction G V] {X : SimpleGraph V}

def edgeToFirstVertex (u v : V) : edgeGroup G u v→*MulAction.stabilizer G u :=
  Subgroup.inclusion inf_le_left

def edgeToSecondVertex (u v : V) : edgeGroup G u v→*MulAction.stabilizer G v :=
  Subgroup.inclusion inf_le_right

variable (tree : X.IsTree) (moves : WNPlane.TreeAction.Preserves G X)
variable (safe : WithoutInversions G X)

include tree moves safe in
private theorem vertex_stabilizer_from_edge_geometry {T : Type} {ev : T→G}
    (m : Marking ev) (C : ℕ) (hyp : Rips.FourPoint (wordDistance m) C)
    (edges : ∀ u v,X.Adj u v → ∃ Q,IsQuasiconvex m (edgeGroup G u v) Q)
    (u : V) : ∃ Q,IsQuasiconvex m (MulAction.stabilizer G u) Q := by
  let D := WNPlane.TreeAction.action tree u moves
  have no : MullerSchupp.GroupTree.NoInversion D := by
    intro g x y e left right
    exact safe g ((WNPlane.TreeAction.adjacency tree u x y).mp e) left right
  exact WNPlane.TreeAction.vertex_stabilizer_quasiconvex_of_tree_edges D m C hyp u no (fun v w e=>
    edges v w ((WNPlane.TreeAction.adjacency tree u v w).mp e))

private theorem range_of_marked_incidence {H : Type} [Group H] (A : Subgroup G) (K : Subgroup G)
    (f : H→*A) (read : (A.subtype.comp f).range=K) :
    A.subtype '' (f.range : Set A)=(K : Set G) := by
  rw [←read]
  ext x
  constructor
  · rintro ⟨w,⟨h,rfl⟩,rfl⟩
    exact ⟨h,rfl⟩
  · rintro ⟨h,rfl⟩
    exact ⟨f h,⟨h,rfl⟩,rfl⟩

set_option maxHeartbeats 1100000 in
include tree moves safe in
theorem actual_edge_has_compatible_proper_wall_banks {T : Type} {ev : T→G}
    (m : Marking ev) (C : ℕ) (hyp : Rips.FourPoint (wordDistance m) C)
    (edges : ∀ u v,X.Adj u v → ∃ Q,IsQuasiconvex m (edgeGroup G u v) Q)
    {u v : V} (edge : X.Adj u v)
    (left : VirtualFiniteSpecialModel (MulAction.stabilizer G u))
    (right : VirtualFiniteSpecialModel (MulAction.stabilizer G v)) :
    ∃ (B₁ B₂ : Type) (gen₁ : B₁→MulAction.stabilizer G u) (gen₂ : B₂→MulAction.stabilizer G v)
      (m₁ : Marking gen₁) (m₂ : Marking gen₂) (D₁ D₂ : ℕ),
      Rips.FourPoint (wordDistance m₁) D₁ ∧ Rips.FourPoint (wordDistance m₂) D₂ ∧
      Nonempty (CompatibleProperEdgeWalls m₁ m₂ (edgeToFirstVertex u v) (edgeToSecondVertex u v)) := by
  let L := MulAction.stabilizer G u
  let R := MulAction.stabilizer G v
  let H := edgeGroup G u v
  obtain ⟨A,qA⟩ := vertex_stabilizer_from_edge_geometry tree moves safe m C hyp edges u
  obtain ⟨B,qB⟩ := vertex_stabilizer_from_edge_geometry tree moves safe m C hyp edges v
  obtain ⟨Q,qQ⟩ := edges u v edge
  have rangeL : L.subtype.range=L := Subgroup.range_subtype L
  have rangeR : R.subtype.range=R := Subgroup.range_subtype R
  have rangeH : H.subtype.range=H := Subgroup.range_subtype H
  obtain ⟨I,gen₁,m₁,D₁,hyp₁,pullL⟩ :=
    marked_geometry_of_quasiconvex_embedding m C hyp L.subtype L.subtype_injective A (rangeL.symm ▸ qA)
  obtain ⟨J,gen₂,m₂,D₂,hyp₂,pullR⟩ :=
    marked_geometry_of_quasiconvex_embedding m C hyp R.subtype R.subtype_injective B (rangeR.symm ▸ qB)
  obtain ⟨_,_,mark,D,hypH,_⟩ :=
    marked_geometry_of_quasiconvex_embedding m C hyp H.subtype H.subtype_injective Q (rangeH.symm ▸ qQ)
  let f := edgeToFirstVertex (G:=G) u v
  let g := edgeToSecondVertex (G:=G) u v
  have fReads : (L.subtype.comp f).range=H := rangeH
  have gReads : (R.subtype.comp g).range=H := rangeH
  have nearL := (pullL (f.range : Set L)).mpr ⟨Q,(range_of_marked_incidence L H f fReads).symm ▸ qQ⟩
  have nearR := (pullR (g.range : Set R)).mpr ⟨Q,(range_of_marked_incidence R H g gReads).symm ▸ qQ⟩
  have injL : Function.Injective f := Subgroup.inclusion_injective inf_le_left
  have injR : Function.Injective g := Subgroup.inclusion_injective inf_le_right
  have lawL : Electric.Combing.toGroup L=L.toGroup := Group.ext rfl
  have lawR : Electric.Combing.toGroup R=R.toGroup := Group.ext rfl
  have leftModel : @VirtualFiniteSpecialModel L (Electric.Combing.toGroup L) := lawL.symm ▸ left
  have rightModel : @VirtualFiniteSpecialModel R (Electric.Combing.toGroup R) := lawR.symm ▸ right
  exact ⟨I,J,gen₁,gen₂,m₁,m₂,D₁,D₂,hyp₁,hyp₂,
    compatible_proper_edge_walls mark D hypH D₁ hyp₁ D₂ hyp₂ f injL nearL g injR nearR leftModel rightModel⟩

end
end WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls.actual_edge_has_compatible_proper_wall_banks
