import WellNestedWordProblem.MalnormalSpecialQuotients.BasedIntersectionCover

/-! An exact based intersection persists under refinement on an
embedded carrier whose restricted stabilizer is retained. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients

open WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling
open scoped Pointwise
noncomputable section

variable {G W I : Type} [Group G] [MulAction G W]

theorem exact_intersection_after_refining_with_carrier
    (K H : Subgroup G) (below : H≤K) (C : Set W) (B : I→Set W)
    (keep : MulAction.stabilizer G C⊓K≤H)
    (embed : ∀ g∈K, ∀ x∈C, g • x∈C → g∈MulAction.stabilizer G C) :
    letI := MulAction.compHom W K.subtype
    letI := MulAction.compHom W H.subtype
    let q := vertex (V := W) K
    let r := vertex (V := W) H
    q '' C∩(⋂ i, q '' B i)=q '' (C∩(⋂ i, B i)) →
      r '' C∩(⋂ i, r '' B i)=r '' (C∩(⋂ i, B i)) := by
  let _ := MulAction.compHom W K.subtype
  let _ := MulAction.compHom W H.subtype
  let q := vertex (V := W) K
  let r := vertex (V := W) H
  change q '' C∩(⋂ i, q '' B i)=q '' (C∩(⋂ i, B i)) →
    r '' C∩(⋂ i, r '' B i)=r '' (C∩(⋂ i, B i))
  intro exact_
  apply Set.Subset.antisymm
  · rintro _ ⟨⟨x,hx,rfl⟩,inter⟩
    have qIn : q x∈q '' C∩(⋂ i, q '' B i) := by
      refine ⟨⟨x,hx,rfl⟩,Set.mem_iInter.mpr ?_⟩
      intro i
      obtain ⟨y,hy,read⟩ := Set.mem_iInter.mp inter i
      obtain ⟨g,move⟩ := Quotient.exact read
      let k : K := ⟨g.val,below g.property⟩
      have qEq : q y=q x := (congrArg q (show k • x=y from move)).symm.trans
        (vertex_smul k x)
      exact ⟨y,hy,qEq⟩
    rw [exact_] at qIn
    obtain ⟨y,⟨hy,hB⟩,read⟩ := qIn
    obtain ⟨g,move⟩ := Quotient.exact read
    have gIn : g.val∈MulAction.stabilizer G C := embed g.val g.property x hx
      ((show g.val • x=y from move).symm ▸ hy)
    let h : H := ⟨g.val,keep ⟨gIn,g.property⟩⟩
    exact ⟨y,⟨hy,hB⟩,(congrArg r (show h • x=y from move)).symm.trans (vertex_smul h x)⟩
  · rintro _ ⟨x,⟨hc,hb⟩,rfl⟩
    exact ⟨⟨x,hc,rfl⟩,Set.mem_iInter.mpr (fun i => ⟨x,Set.mem_iInter.mp hb i,rfl⟩)⟩

end
end WellNestedWordProblem.MalnormalSpecialQuotients

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.exact_intersection_after_refining_with_carrier
