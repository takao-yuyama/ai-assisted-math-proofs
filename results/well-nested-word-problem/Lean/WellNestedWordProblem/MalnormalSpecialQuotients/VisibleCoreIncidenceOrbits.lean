import WellNestedWordProblem.MalnormalSpecialQuotients.CoreCosetVisibility
import WellNestedWordProblem.MalnormalSpecialQuotients.AssembledTransverseWalls
import WellNestedWordProblem.MalnormalSpecialQuotients.UniqueOrbitRepresentatives

/-! A finite edge-orbit bank for a subgroup core gives a finite
bank of visible incidences at every coset and vertex. The moving
group there is the stabilizer of the coset in the vertex group. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling

open MullerSchupp.GroupComparisons (GroupLaw)
open SimpleGraph WellNestedWordProblem.Geometry WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {G V I : Type} [GroupLaw G] [MulAction G V] [Finite I] {X : SimpleGraph V}
variable (moves : WNPlane.TreeAction.Preserves G X)

private theorem mapped_coset_stabilizer_reads (H : Subgroup G) (v : V) (g k : G) :
    k ∈ (MulAction.stabilizer (MulAction.stabilizer G v) (QuotientGroup.mk g : G⧸H)).map
      (MulAction.stabilizer G v).subtype ↔ k • v = v ∧ g⁻¹*k*g ∈ H := by
  let A := MulAction.stabilizer G v
  have trace (h : A) : h • (QuotientGroup.mk g : G⧸H) = QuotientGroup.mk g ↔ g⁻¹*h.val*g ∈ H := by
    change (QuotientGroup.mk (h.val*g) : G⧸H) = QuotientGroup.mk g ↔ _
    rw [QuotientGroup.eq]
    have value : (h.val*g)⁻¹*g = (g⁻¹*h.val*g)⁻¹ := by group
    rw [value, H.inv_mem_iff]
  constructor
  · rintro ⟨h,hh,rfl⟩
    exact ⟨h.property,(trace h).mp hh⟩
  · rintro ⟨hv,inH⟩
    exact ⟨⟨k,hv⟩,(trace ⟨k,hv⟩).mpr inH,rfl⟩

theorem finite_incidence_bank_for_visible_core_coset (H : Subgroup G) (U : Set V)
    (stable : ∀ (h : H) x, h.val • x ∈ U ↔ x ∈ U)
    (at_ : I → X.Dart) (edgeBank : ∀ d : X.Dart, d.fst ∈ U → d.snd ∈ U →
      ∃ (i : I) (h : H), h.val • (at_ i).fst = d.fst ∧ h.val • (at_ i).snd = d.snd)
    (v : V) (g : G) :
    letI := treeDartAction (G:=G) moves
    let K := (MulAction.stabilizer (MulAction.stabilizer G v) (QuotientGroup.mk g : G⧸H)).map
      (MulAction.stabilizer G v).subtype
    HasOrbitBank K {d : X.Dart | d.fst = v ∧ g⁻¹ • d.fst ∈ U ∧ g⁻¹ • d.snd ∈ U} := by
  let _ := treeDartAction (G:=G) moves
  dsimp only
  let K := (MulAction.stabilizer (MulAction.stabilizer G v) (QuotientGroup.mk g : G⧸H)).map
    (MulAction.stabilizer G v).subtype
  let Good := {i : I // (at_ i).fst ∈ U ∧ (at_ i).snd ∈ U ∧ ∃ h : H,(g*h.val) • (at_ i).fst = v}
  let h₀ (i : Good) : H := i.property.2.2.choose
  let r (i : Good) : X.Dart := (g*(h₀ i).val) • at_ i.val
  have first (i : Good) : (r i).fst = v := i.property.2.2.choose_spec
  have places (i : Good) : g⁻¹ • (r i).fst ∈ U ∧ g⁻¹ • (r i).snd ∈ U := by
    change g⁻¹ • ((g*(h₀ i).val) • (at_ i.val).fst) ∈ U ∧
      g⁻¹ • ((g*(h₀ i).val) • (at_ i.val).snd) ∈ U
    simp only [mul_smul, inv_smul_smul, stable]
    exact ⟨i.property.1, i.property.2.1⟩
  refine ⟨Good,inferInstance,r,Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨i,k,rfl⟩
    obtain ⟨atV,inside⟩ := (mapped_coset_stabilizer_reads H v g k.val).mp k.property
    change k.val • (r i).fst = v ∧ g⁻¹ • (k.val • (r i).fst) ∈ U ∧ g⁻¹ • (k.val • (r i).snd) ∈ U
    let h : H := ⟨g⁻¹*k.val*g,inside⟩
    have read (y : V) : g⁻¹ • (k.val • y) = h.val • (g⁻¹ • y) := by
      change _ = (g⁻¹*k.val*g) • (g⁻¹ • y)
      simp only [mul_smul, smul_inv_smul]
    refine ⟨(congrArg (k.val • ·) (first i)).trans atV, ?_, ?_⟩
    · rw [read]
      exact (stable h _).mpr (places i).1
    · rw [read]
      exact (stable h _).mpr (places i).2
  · intro d hd
    change d.fst = v ∧ g⁻¹ • d.fst ∈ U ∧ g⁻¹ • d.snd ∈ U at hd
    obtain ⟨i,h,atA,atB⟩ := edgeBank (g⁻¹ • d) hd.2.1 hd.2.2
    have near : h.val • at_ i = g⁻¹ • d := Dart.ext _ _ (Prod.ext atA atB)
    have read : (g*h.val) • at_ i = d := by rw [mul_smul,near,smul_inv_smul]
    let j : Good := ⟨i,(stable h _).mp (atA.symm ▸ hd.2.1),
      (stable h _).mp (atB.symm ▸ hd.2.2),h, (congrArg (fun e : X.Dart => e.fst) read).trans hd.1⟩
    let k := g*h.val*(h₀ j).val⁻¹*g⁻¹
    have hit : k • r j = d := by
      change k • ((g*(h₀ j).val) • at_ i) = d
      rw [←mul_smul]
      have eq : k*(g*(h₀ j).val) = g*h.val := by dsimp [k]; group
      rwa [eq]
    have atV : k • v = v := by
      have atW := congrArg (fun e : X.Dart => e.fst) hit
      change k • (r j).fst = d.fst at atW
      rwa [first j,hd.1] at atW
    have inH : g⁻¹*k*g ∈ H := by
      have value : g⁻¹*k*g = h.val*(h₀ j).val⁻¹ := by dsimp [k]; group
      rw [value]
      exact H.mul_mem h.property (H.inv_mem (h₀ j).property)
    exact ⟨j,⟨k,(mapped_coset_stabilizer_reads H v g k).mpr ⟨atV,inH⟩⟩,hit⟩

end
end WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling.finite_incidence_bank_for_visible_core_coset
