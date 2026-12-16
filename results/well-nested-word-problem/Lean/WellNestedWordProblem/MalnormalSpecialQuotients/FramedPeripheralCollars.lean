import WNGeometryFiniteFrameSlice
import WellNestedWordProblem.MalnormalSpecialQuotients.PeripheralIntersection

/-! Pass a peripheral family to the finite frame product by taking
the full preimage under the projection. This preserves the almost
malnormal condition used for bounded overlap of distinct collars. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Walls WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.MalnormalSpecialQuotients.Superconvex
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {G Q I T : Type} [GroupLaw G] [Group Q] [Finite Q] {ev : T→G}

def framedPeripheral (H : Subgroup G) : Subgroup (G×Q) := H.comap (MonoidHom.fst G Q)

theorem framed_peripherals_almost_malnormal (P : I→Subgroup G)
    (apart : ∀ i j g,Infinite (P i⊓(P j).map (MulAut.conj g).toMonoidHom : Subgroup G) →
      i=j ∧ g∈P i) (i j : I) (g : G×Q)
    (large : Infinite (framedPeripheral (Q:=Q) (P i)⊓
      (framedPeripheral (P j)).map (MulAut.conj g).toMonoidHom : Subgroup (G×Q))) :
    i=j ∧ g∈framedPeripheral (P i) := by
  let J := P i⊓(P j).map (MulAut.conj g.1).toMonoidHom
  have big : Infinite J := by
    by_contra! finite
    let _ : Finite J := finite
    let inj (x : ↥(framedPeripheral (Q:=Q) (P i)⊓
        (framedPeripheral (P j)).map (MulAut.conj g).toMonoidHom : Subgroup (G×Q))) : J×Q :=
      (⟨x.val.1,by
        refine ⟨x.property.1,?_⟩
        obtain ⟨a,ha,read⟩ := x.property.2
        exact ⟨a.1,ha,congrArg Prod.fst read⟩⟩,x.val.2)
    let small := Finite.of_injective inj (fun x y e=>Subtype.ext
      (Prod.ext (congrArg (fun z : J×Q=>z.1.val) e) (congrArg (fun z : J×Q=>z.2) e)))
    exact (not_finite_iff_infinite.mpr large) small
  exact apart i j g.1 big

theorem framed_peripheral_is_quasiconvex (m : Marking ev) (C R : ℕ)
    (hyp : Rips.FourPoint (wordDistance m) C) (H : Subgroup G) (qc : IsQuasiconvex m H R) :
    letI := WNPlane.projectLaw (G×Q)
    SetConvex (wordDistance (finiteFrameMarking (Q:=Q) m))
      {g | g.1∈H} (2+R+4*(C+2)) := by
  let _ := WNPlane.projectLaw (G×Q)
  let n := finiteFrameMarking (Q:=Q) m
  let D := wordDistance n
  let Y : Set (G×Q) := {g | g.1∈H ∧ g.2=1}
  have cv : SetConvex D Y R := finite_frame_quasiconvex_slice m qc 1
  have nearby (g : G×Q) (h : g.1∈H) : g∈Superconvex.neighborhood D Y 1 := by
    refine ⟨(g.1,1),⟨h,rfl⟩,?_⟩
    have short := (finite_frame_projection_metric m g (g.1,1)).2
    rw [(wordDistance m).refl] at short
    exact short
  intro p start finish i hi
  obtain ⟨x,hx,near⟩ := WellNestedWordProblem.MalnormalSpecialQuotients.Superconvex.segment_near (OrdinaryHyperbolicity.geodesic n) (C+2) R
    (finite_frame_hyperbolicity (Q:=Q) m C hyp) Y cv p 1
    (nearby p.first start) (nearby p.last finish) i hi
  exact ⟨x,hx.1,near⟩

end
end WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls.framed_peripherals_almost_malnormal
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls.framed_peripheral_is_quasiconvex
