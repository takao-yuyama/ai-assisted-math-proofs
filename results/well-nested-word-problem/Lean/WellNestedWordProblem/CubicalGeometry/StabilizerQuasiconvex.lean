import WellNestedWordProblem.CubicalGeometry.CellQuotients
import WNGeometryQuasiconvexGenerators
import WNGeometryQuasiconvexTransport

/-! The setwise stabilizer of a finite cube is quasiconvex. Its
finite-index pointwise stabilizer is the intersection of its vertex
stabilizers. This also gives finite generation for all incidence groups. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.TriangleCore
attribute [local instance] Electric.Combing.toGroup
variable {G T : Type} [GroupLaw G] {ev : T → G} {seeds : List (Set G)}

def pointGroup (c : Finset (Orientation seeds)) : Subgroup G := c.inf orientationStabilizer

theorem at_point (g : G) (v : Orientation seeds) :
    g ∈ orientationStabilizer v ↔ translateChoice g v = v := by
  rw [fixed_iff]
  constructor
  · intro h
    simpa [translateChoice_mul] using (congrArg (translateChoice g) h).symm
  · intro h
    simpa [translateChoice_mul] using (congrArg (translateChoice g⁻¹) h).symm

theorem mem_pointGroup {c : Finset (Orientation seeds)} {g : G} :
    g ∈ pointGroup c ↔ ∀ v ∈ c, translateChoice g v = v := by
  classical
  induction c using Finset.induction_on with
  | empty => simp [pointGroup]
  | insert v c fresh ih =>
    rw [pointGroup, Finset.inf_insert, Subgroup.mem_inf, at_point]
    change (_ ∧ g ∈ pointGroup c) ↔ _
    rw [ih]
    simp

theorem point_le (c : Finset (Orientation seeds)) : pointGroup c ≤ stabilizer c := by
  intro g hg v
  constructor
  · intro h
    have inv := mem_pointGroup.mp ((pointGroup c).inv_mem hg) _ h
    have eq : v = translateChoice g v := by simpa [translateChoice_mul] using inv
    exact eq.symm ▸ h
  · intro h
    rw [mem_pointGroup.mp hg v h]
    exact h

theorem point_index (c : Finset (Orientation seeds)) :
    ((pointGroup c).subgroupOf (stabilizer c)).FiniteIndex := by
  apply Subgroup.finiteIndex_of_le (H := (permute c).ker)
  intro g hg
  apply mem_pointGroup.mpr
  intro v hv
  have h : permute c g = 1 := hg
  exact congrArg (fun s : c => s.val) (congrArg (fun p : Equiv.Perm c => p ⟨v,hv⟩) h)

theorem point_convex (m : Marking ev) (c : Finset (Orientation seeds))
    (qc : ∀ u ∈ c, ∃ Q, IsQuasiconvex m (orientationStabilizer u) Q) :
    ∃ Q, IsQuasiconvex m (pointGroup c) Q := by
  classical
  induction c using Finset.induction_on with
  | empty =>
    refine ⟨0, fun a _ _ i _ => ⟨a.v i,by simp [pointGroup],?_⟩⟩
    rw [(wordDistance m).refl]
  | insert u c fresh ih =>
    obtain ⟨R, hr⟩ := qc u (by simp)
    obtain ⟨Q, hq⟩ := ih (by intro v hv; exact qc v (by simp [hv]))
    simpa [pointGroup] using intersection m _ _ hr hq

theorem finite_extension_convex (m : Marking ev) (C : Nat) (hyp : Rips.FourPoint (wordDistance m) C)
    (H V : Subgroup G) (le : H ≤ V) [(H.subgroupOf V).FiniteIndex]
    {Q : Nat} (qc : IsQuasiconvex m H Q) : ∃ R, IsQuasiconvex m V R := by
  classical
  let L := H.subgroupOf V
  let _ := Fintype.ofFinite (V ⧸ L)
  let len (q : V ⧸ L) := m.norm.len q.out.val
  let R := Finset.univ.sup len
  apply Exists.intro (Q+4*R+C)
  apply hausdorff (OrdinaryHyperbolicity.geodesic m) C hyp (H : Set G) (V : Set G) Q R qc
  · intro g hg
    let a : V := ⟨g,hg⟩
    let q : V ⧸ L := QuotientGroup.mk a⁻¹
    obtain ⟨k,eq⟩ := QuotientGroup.mk_out_eq_mul (s := L) a⁻¹
    refine ⟨k.val.val,k.property,?_⟩
    have bound : m.norm.len q.out.val ≤ R := Finset.le_sup (f := len) (Finset.mem_univ q)
    change m.norm.len (g⁻¹*k.val.val) ≤ R
    change m.norm.len ((QuotientGroup.mk a⁻¹ : V ⧸ L).out.val) ≤ R at bound
    rwa [eq] at bound
  · intro g hg
    exact ⟨g, le hg, by rw [(wordDistance m).refl]; omega⟩

theorem stabilizer_convex (m : Marking ev) (C : Nat) (hyp : Rips.FourPoint (wordDistance m) C)
    (c : Finset (Orientation seeds)) (qc : ∀ u ∈ c, ∃ Q, IsQuasiconvex m (orientationStabilizer u) Q) :
    ∃ Q, IsQuasiconvex m (stabilizer c) Q := by
  obtain ⟨Q, hq⟩ := point_convex m c qc
  let _ := point_index c
  exact finite_extension_convex m C hyp _ _ (point_le c) hq

#print axioms stabilizer_convex
end WellNestedWordProblem.Geometry.Walls.CubicalCenter
