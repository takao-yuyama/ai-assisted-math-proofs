import WellNestedWordProblem.MalnormalSpecialQuotients.CompatibleProperEdgeWalls
import WellNestedWordProblem.MalnormalSpecialQuotients.VertexWallBankAssembly

/-! Apply compatible edge extension to the identity incidence
to obtain the proper base bank used at every original vertex.
Adding the banks of the proper incident edges preserves it. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Walls WellNestedWordProblem.Geometry.Quasiconvex
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {G T : Type} [GroupLaw G] {ev : T→G}

theorem virtual_special_group_has_proper_cut_bank (m : Marking ev) (C : ℕ)
    (hyp : Rips.FourPoint (wordDistance m) C) (model : VirtualFiniteSpecialModel G) :
    ∃ (I : Type) (_ : Finite I) (B : MarkedCutBank m I),
      ∀ r,{g : G | (physicalSeparators B.wallSide 1 g).ncard≤r}.Finite := by
  let f := MonoidHom.id G
  have range : f.range=⊤ := MonoidHom.range_eq_top.mpr Function.surjective_id
  have all : ∃ Q,IsQuasiconvex m f.range Q := by
    rw [range]
    exact ⟨0,fun a _ _ j _=>⟨a.v j,Subgroup.mem_top _,((wordDistance m).refl _).le⟩⟩
  obtain ⟨B⟩ := compatible_proper_edge_walls m C hyp C hyp C hyp f Function.injective_id all
    f Function.injective_id all model model
  let _ : Finite B.Index := B.finiteIndex
  let j := cosetWallEmbedding f B.group B.left.stabilizing B.traceL
  refine ⟨B.Index,B.finiteIndex,B.left,fun r=>(B.proper r).subset ?_⟩
  intro g bound
  have sub : j '' physicalSeparators B.side 1 g ⊆ physicalSeparators B.left.wallSide 1 g := by
    rintro _ ⟨w,h,rfl⟩
    change B.left.wallSide (j w) 1≠B.left.wallSide (j w) g
    have base := B.readsL w 1
    have target := B.readsL w g
    change B.left.wallSide (j w) 1=B.side w 1 at base
    change B.left.wallSide (j w) g=B.side w g at target
    rw [base,target]
    exact h
  have le := Set.ncard_le_ncard sub (B.left.locally_finite 1 g)
  rw [Set.ncard_image_of_injective _ j.injective] at le
  exact le.trans bound

end
end WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeWalls.virtual_special_group_has_proper_cut_bank
