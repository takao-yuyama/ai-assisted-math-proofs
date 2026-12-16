import WellNestedWordProblem.CubicalGeometry.InducedPeripheralGroups
import WellNestedWordProblem.CubicalGeometry.PeripheralTransport

/-! The induced peripheral groups, after deleting repetitions up to
conjugacy inside the original subgroup, form an almost malnormal
family. The list of representatives is finite. -/
namespace WellNestedWordProblem.CubicalGeometry.Depth.Incidence
open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.Geometry
attribute [local instance] Electric.Combing.toGroup
variable {G I : Type} [GroupLaw G] [Fintype I] {H:I→Subgroup G} [DecidableEq (Coset H)] {F : Family H} {i:I}

noncomputable def tag (a:Incidence F i) : Coset (fun c:F.configs => setwise G c.val) :=
  representative _ a.1 a.repr⁻¹

theorem stabilizer (a:Incidence F i) : MulAction.stabilizer (H i) a.tag=a.peripheral := by
  ext g
  rw [MulAction.mem_stabilizer_iff]
  change g.val • (representative _ a.1 a.repr⁻¹) = _ ↔ _
  unfold tag
  rw [fixes_rep]
  change a.repr⁻¹⁻¹*g.val*a.repr⁻¹∈setwise G a.1.val ↔ a.repr*g.val*a.repr⁻¹∈setwise G a.1.val
  rw [inv_inv]

theorem separate (a b : Incidence F i) (h : H i)
    (large : Infinite (a.peripheral⊓b.peripheral.map (MulAut.conj h).toMonoidHom : Subgroup (H i))) :
    a.tag=h • b.tag := by
  classical
  let P (c:F.configs) := setwise G c.val
  have am (c d : F.configs) (r:G) (big : Infinite (P c⊓(P d).map (MulAut.conj r).toMonoidHom : Subgroup G)) : c=d ∧ r∈P c := by
    obtain ⟨eq,mem⟩ := F.almost_malnormal c.val c.property d.val d.property r big
    exact ⟨Subtype.ext eq.symm,mem⟩
  rw [←stabilizer a,←stabilizer b,←MulAction.stabilizer_smul_eq_stabilizer_map_conj] at large
  by_contra ne
  let S := MulAction.stabilizer (H i) a.tag⊓MulAction.stabilizer (H i) (h • b.tag)
  let D := MulAction.stabilizer G a.tag⊓MulAction.stabilizer G (h.val • b.tag)
  let f (s:S) : D := ⟨s.val.val,s.property.1,s.property.2⟩
  let _ := cosets_almost_malnormal P am a.tag (h.val • b.tag) ne
  exact @not_finite _ large (Finite.of_injective f (fun x y eq => Subtype.ext (Subtype.ext (congrArg (fun d:D=>d.val) eq))))

theorem finite_reduced (F : Family H) (i : I) :
    ∃S : Finset (Incidence F i),
      (∀a:Incidence F i,∃b∈S,∃h:H i,a.tag=h • b.tag) ∧
      ∀a∈S,∀b∈S,∀h:H i,Infinite (a.peripheral⊓b.peripheral.map (MulAut.conj h).toMonoidHom : Subgroup (H i)) →
        a=b ∧ h∈a.peripheral := by
  classical
  let T := Incidence F i
  let X := Coset (fun c:F.configs => setwise G c.val)
  let orbit (a:T) : MulAction.orbitRel.Quotient (H i) X := Quotient.mk _ a.tag
  let keys := Finset.univ.image orbit
  have witness (k:keys) : ∃a:T,orbit a=k.val := by
    obtain ⟨a,_,eq⟩ := Finset.mem_image.mp k.property
    exact ⟨a,eq⟩
  choose rep image using witness
  let S := Finset.univ.image rep
  refine ⟨S,?_,?_⟩
  · intro a
    let k : keys := ⟨orbit a,Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩
    obtain ⟨g,hg⟩ := Quotient.eq.mp ((image k).symm : orbit a=orbit (rep k))
    exact ⟨rep k,Finset.mem_image_of_mem _ (Finset.mem_univ _),g,hg.symm⟩
  · intro a ha b hb g live
    have hit := separate a b g live
    have equal : orbit a=orbit b := Quotient.eq.mpr ⟨g,hit.symm⟩
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp hb
    have eq : k=l := Subtype.ext ((image k).symm.trans (equal.trans (image l)))
    subst l
    exact ⟨rfl,stabilizer (rep k) ▸ MulAction.mem_stabilizer_iff.mpr hit.symm⟩

#print axioms finite_reduced
end WellNestedWordProblem.CubicalGeometry.Depth.Incidence
