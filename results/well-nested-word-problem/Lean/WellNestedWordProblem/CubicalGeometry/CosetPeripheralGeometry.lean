import WellNestedWordProblem.CubicalGeometry.TaggedCosets
import WellNestedWordProblem.CubicalGeometry.StabilizerQuasiconvex

/-! Setwise stabilizers of nonempty finite configurations of left cosets
of quasiconvex virtually free subgroups are themselves quasiconvex and
virtually free. This covers the induced peripheral groups. -/
namespace WellNestedWordProblem.CubicalGeometry.Depth
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.Walls.CubicalCenter
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open scoped Pointwise
attribute [local instance] Electric.Combing.toGroup
variable {G T I : Type} [GroupLaw G] {ev : T → G}

theorem conjugate_convex (m : Marking ev) (C : Nat) (hyp : Rips.FourPoint (wordDistance m) C)
    (H : Subgroup G) (r : G) {Q : Nat} (qc : IsQuasiconvex m H Q) :
    ∃ R, IsQuasiconvex m (H.map (MulAut.conj r).toMonoidHom) R := by
  let L := max (m.norm.len r) (m.norm.len r⁻¹)
  let S := (r*·) '' (H : Set G)
  let T' := H.map (MulAut.conj r).toMonoidHom
  refine ⟨_,hausdorff (OrdinaryHyperbolicity.geodesic m) C hyp S (T' : Set G) Q L
    (translate m _ Q qc r) ?_ ?_⟩
  · rintro _ ⟨a,ha,rfl⟩
    refine ⟨r*a,⟨a,ha,rfl⟩,?_⟩
    change m.norm.len ((r*a*r⁻¹)⁻¹*(r*a)) ≤ L
    rw [show (r*a*r⁻¹)⁻¹*(r*a) = r by group]
    exact le_max_left _ _
  · rintro _ ⟨a,ha,rfl⟩
    refine ⟨r*a*r⁻¹,⟨a,ha,rfl⟩,?_⟩
    change m.norm.len ((r*a)⁻¹*(r*a*r⁻¹)) ≤ L
    rw [show (r*a)⁻¹*(r*a*r⁻¹) = r⁻¹ by group]
    exact le_max_right _ _

theorem coset_stabilizer (H : I → Subgroup G) (a : Coset H) :
    MulAction.stabilizer G a = (H a.label).map (MulAut.conj a.coset.out).toMonoidHom := by
  ext g
  rw [MulAction.mem_stabilizer_iff,fixes_coset]
  constructor
  · intro mem
    exact ⟨_,mem,show a.coset.out*(a.coset.out⁻¹*g*a.coset.out)*a.coset.out⁻¹=g by group⟩
  · rintro ⟨z,hz,rfl⟩
    change a.coset.out⁻¹*(a.coset.out*z*a.coset.out⁻¹)*a.coset.out ∈ _
    simpa [mul_assoc] using hz

theorem pointwise_convex (m : Marking ev) (C : Nat) (hyp : Rips.FourPoint (wordDistance m) C)
    (H : I → Subgroup G) [DecidableEq (Coset H)] (qc : ∀ i, ∃ Q, IsQuasiconvex m (H i) Q)
    (c : Finset (Coset H)) : ∃ R, IsQuasiconvex m (pointwise G c) R := by
  classical
  induction c using Finset.induction_on with
  | empty =>
    refine ⟨0,fun a _ _ i _ => ⟨a.v i,(mem_fixingSubgroup_iff G).mpr (by simp),?_⟩⟩
    rw [(wordDistance m).refl]
  | insert a c fresh ih =>
    obtain ⟨S,hs⟩ := ih
    obtain ⟨Q,hq⟩ := qc a.label
    obtain ⟨U,hu⟩ := conjugate_convex m C hyp (H a.label) a.coset.out hq
    rw [←coset_stabilizer] at hu
    have insert_eq : pointwise G (insert a c) = MulAction.stabilizer G a ⊓ pointwise G c := by
      ext g
      simp [mem_fixingSubgroup_iff,MulAction.mem_stabilizer_iff]
    rw [insert_eq]
    exact intersection m _ _ hu hs

/-- Setwise stabilizers of finite coset configurations stay quasiconvex
for an arbitrary family of quasiconvex cell groups. -/
theorem setwise_convex (m : Marking ev) (C : Nat) (hyp : Rips.FourPoint (wordDistance m) C)
    (H : I → Subgroup G) [DecidableEq (Coset H)] (qc : ∀ i, ∃ Q, IsQuasiconvex m (H i) Q)
    (c : Finset (Coset H)) : ∃ R, IsQuasiconvex m (setwise G c) R := by
  have _ := pointwise_finite_index G c
  obtain ⟨Q,pc⟩ := pointwise_convex m C hyp H qc c
  exact finite_extension_convex m C hyp _ _ (pointwise_le G c) pc

theorem coset_peripheral_geometry (m : Marking ev) (C : Nat) (hyp : Rips.FourPoint (wordDistance m) C)
    (H : I → Subgroup G) [DecidableEq (Coset H)] (qc : ∀ i, ∃ Q, IsQuasiconvex m (H i) Q)
    (vf : ∀ i, FreeSub (H i)) (c : Finset (Coset H)) (nonempty_ : c.Nonempty) :
    (∃ R, IsQuasiconvex m (setwise G c) R) ∧ FreeSub (setwise G c) := by
  have _ := pointwise_finite_index G c
  refine ⟨setwise_convex m C hyp H qc c,?_⟩
  obtain ⟨a,ha⟩ := nonempty_
  have sub : pointwise G c ≤ MulAction.stabilizer G a := fun _ mem => (mem_fixingSubgroup_iff G).mp mem a ha
  have eq := coset_stabilizer H a
  let f := (H a.label).equivMapOfInjective (MulAut.conj a.coset.out).toMonoidHom (MulAut.conj a.coset.out).injective
  have free : FreeSub (MulAction.stabilizer G a) := eq ▸
    free_under_embedding f.symm.toMonoidHom f.symm.injective (vf a.label)
  have local_ := free_under_embedding (Subgroup.inclusion sub) (Subgroup.inclusion_injective sub) free
  exact finite_index_intersection (pointwise G c) (setwise G c) local_

#print axioms coset_peripheral_geometry
end WellNestedWordProblem.CubicalGeometry.Depth
