import WNGeometryCombinationQuasiconvex
import WNGeometryCombinationAmalgam

/-! Simultaneous quasiconvexity and the universal property of amalgamation
for the same finite-index peripheral refinement. -/
namespace WellNestedWordProblem.Geometry.Quasiconvex
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Amalgam
variable {G T : Type} [GroupLaw G] {ev : T→G}
attribute [local instance] Electric.Combing.toGroup

theorem quasiconvex_amalgam (m : Marking ev) (C : Nat) (hyp : Rips.FourPoint (wordDistance m) C)
    (H J : Subgroup G) [Finite (H⊓J : Subgroup G)] {P Q : Nat}
    (qh : IsQuasiconvex m H P) (qj : IsQuasiconvex m J Q)
    (malnormal : ∀ h, h∉J → Finite (J⊓J.map (MulAut.conj h).toMonoidHom : Subgroup G))
    (Z : Subgroup J) [Z.FiniteIndex] [IsCyclic Z] :
    ∃ J₀ : Subgroup J,J₀.FiniteIndex ∧
      let K := J₀.map J.subtype
      H⊓K=H⊓J ∧ (∃N,IsQuasiconvex m (H⊔K) N) ∧ CyclicallyReducedInjects H K ∧
        ∀ (F : Type) (_ : Group F) (fh : H→*F) (fk : K→*F),
          (∀g (hh:g∈H) (hk:g∈K),fh ⟨g,hh⟩=fk ⟨g,hk⟩) →
          ∃! φ : (H⊔K:Subgroup G)→*F,φ.comp (includeH H K)=fh ∧ φ.comp (includeJ H K)=fk := by
  classical
  obtain ⟨R₁,test⟩ := cyclic_normal_form m C hyp H J qh qj malnormal
  obtain ⟨R₂,convex⟩ := quasiconvex_of_deep m C hyp H J qh qj malnormal
  obtain ⟨J₀,fi,same,deep⟩ := deep_refinement m H J Z (max R₁ R₂)
  let K := J₀.map J.subtype
  have sub : K≤J := by rintro _ ⟨x,_,rfl⟩; exact x.property
  have normal := normal_of_deep m H J K sub same R₁ (fun k hk => (Nat.le_max_left ..).trans (deep k hk)) test
  have qc := convex J₀ fi same (fun k hk => (Nat.le_max_right ..).trans (deep k hk))
  exact ⟨J₀,fi,same,qc,normal,fun _ _ fh fk => unique_extension H K normal fh fk⟩

#print axioms quasiconvex_amalgam
end WellNestedWordProblem.Geometry.Quasiconvex
