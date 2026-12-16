import WellNestedWordProblem.MalnormalSpecialQuotients.MarkedTreeOrbitIncidences
import WellNestedWordProblem.MalnormalSpecialQuotients.BaseProperCutBank

/-! Choose intrinsic vertex metrics by orbit before extending
the common edge bank. The two incidences of an HNN edge
therefore inherit exactly the same local marking. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex
open WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling WellNestedWordProblem.CubicalGeometry.Depth
attribute [local instance] WNPlane.projectInstance Electric.Combing.toGroup
noncomputable section

variable {G T V : Type} [GroupLaw G] [MulAction G V] {X : SimpleGraph V} {ev : T→G}

private theorem stabilizer_qc_from_tree_geometry (tree : X.IsTree)
    (moves : WNPlane.TreeAction.Preserves G X) (safe : WithoutInversions G X)
    (m : Marking ev) (C : ℕ) (hyp : Rips.FourPoint (wordDistance m) C)
    (qc : ∀ u v,X.Adj u v → ∃ R,IsQuasiconvex m (edgeGroup G u v) R) (u : V) :
    ∃ R,IsQuasiconvex m (MulAction.stabilizer G u) R := by
  let A := WNPlane.TreeAction.action tree u moves
  have no : MullerSchupp.GroupTree.NoInversion A := by
    intro g x y e hx hy
    exact safe g ((WNPlane.TreeAction.adjacency tree u x y).mp e) hx hy
  exact WNPlane.TreeAction.vertex_stabilizer_quasiconvex_of_tree_edges A m C hyp u no
    (fun x y e=>qc x y ((WNPlane.TreeAction.adjacency tree u x y).mp e))

private theorem incidence_image_is_range {E : Type} [Group E] (A : Subgroup G) (f : E→*A) :
    A.subtype '' (f.range : Set A)=((A.subtype.comp f).range : Set G) := by
  ext x
  constructor
  · rintro ⟨u,⟨h,rfl⟩,rfl⟩
    exact ⟨h,rfl⟩
  · rintro ⟨h,rfl⟩
    exact ⟨f h,⟨h,rfl⟩,rfl⟩

structure OrbitMarking (m : Marking ev) (i : Orbit G V) where
  letters : Type
  gen : letters→MulAction.stabilizer G i.out
  marking : Marking gen
  δ : ℕ
  hyperbolic : Rips.FourPoint (wordDistance marking) δ
  quasiconvex_transfer : ∀ S : Set (MulAction.stabilizer G i.out),
    (∃ R,SetConvex (wordDistance marking) S R) ↔
    (∃ R,SetConvex (wordDistance m) ((MulAction.stabilizer G i.out).subtype '' S) R)

set_option maxHeartbeats 750000 in
theorem marked_vertex_orbits_of_quasiconvex_edges (tree : X.IsTree)
    (moves : WNPlane.TreeAction.Preserves G X) (safe : WithoutInversions G X)
    (m : Marking ev) (C : ℕ) (hyp : Rips.FourPoint (wordDistance m) C)
    (qc : ∀ u v,X.Adj u v → ∃ R,IsQuasiconvex m (edgeGroup G u v) R) :
    ∀ i : Orbit G V,Nonempty (OrbitMarking m i) := by
  intro i
  let A := MulAction.stabilizer G i.out
  obtain ⟨Q,hQ⟩ := stabilizer_qc_from_tree_geometry tree moves safe m C hyp qc i.out
  have range : A.subtype.range=A := Subgroup.range_subtype A
  obtain ⟨B,gen,n,δ,localHyp,pullback⟩ := marked_geometry_of_quasiconvex_embedding
    m C hyp A.subtype A.subtype_injective Q (range.symm ▸ hQ)
  exact ⟨⟨B,gen,n,δ,localHyp,pullback⟩⟩

set_option maxHeartbeats 1400000 in
theorem marked_orbit_incidence_has_common_proper_bank
    (m : Marking ev) (C : ℕ) (hyp : Rips.FourPoint (wordDistance m) C)
    (mark : ∀ i : Orbit G V,OrbitMarking m i)
    {u v : V} (R : ℕ) (qc : IsQuasiconvex m (edgeGroup G u v) R)
    (models : ∀ i : Orbit G V,VirtualFiniteSpecialModel (MulAction.stabilizer G i.out)) :
    Nonempty (CompatibleProperEdgeWalls (mark (vertexClass G u)).marking (mark (vertexClass G v)).marking
      (firstOrbitIncidence u v) (secondOrbitIncidence u v)) := by
  let D := edgeGroup G u v
  let L := MulAction.stabilizer G (vertexClass G u).out
  let B := MulAction.stabilizer G (vertexClass G v).out
  let l := mark (vertexClass G u)
  let r := mark (vertexClass G v)
  let f := firstOrbitIncidence (G:=G) u v
  let g := secondOrbitIncidence (G:=G) u v
  have ofD : D.subtype.range=D := Subgroup.range_subtype D
  obtain ⟨_,_,k,δ,hδ,_⟩ := marked_geometry_of_quasiconvex_embedding m C hyp D.subtype
    D.subtype_injective R (ofD.symm ▸ qc)
  have nearL : ∃ Q,SetConvex (wordDistance l.marking) (Set.range f) Q := by
    apply (l.quasiconvex_transfer (f.range : Set L)).mpr
    rw [incidence_image_is_range L f,first_orbit_incidence_ambient_range]
    exact conjugate_convex m C hyp D _ qc
  have nearR : ∃ Q,SetConvex (wordDistance r.marking) (Set.range g) Q := by
    apply (r.quasiconvex_transfer (g.range : Set B)).mpr
    rw [incidence_image_is_range B g,second_orbit_incidence_ambient_range]
    exact conjugate_convex m C hyp D _ qc
  have groupL : Electric.Combing.toGroup L=L.toGroup := Group.ext rfl
  have groupR : Electric.Combing.toGroup B=B.toGroup := Group.ext rfl
  have modelL : @VirtualFiniteSpecialModel L (Electric.Combing.toGroup L) :=
    groupL.symm ▸ models (vertexClass G u)
  have modelR : @VirtualFiniteSpecialModel B (Electric.Combing.toGroup B) :=
    groupR.symm ▸ models (vertexClass G v)
  exact compatible_proper_edge_walls k δ hδ l.δ l.hyperbolic r.δ r.hyperbolic f
    (first_orbit_incidence_injective u v) nearL g (second_orbit_incidence_injective u v) nearR modelL modelR

end
end WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls.marked_orbit_incidence_has_common_proper_bank
