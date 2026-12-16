import WellNestedWordProblem.MalnormalSpecialQuotients.PreferredBasedCarrierModel
import WellNestedWordProblem.MalnormalSpecialQuotients.PeripheralActionRetraction
import WellNestedWordProblem.MalnormalSpecialQuotients.FiniteCompletionKernel

/-! In the preferred embedded carrier all vertices have compatible
developed lifts. Trivial wall projection therefore kills the return
of a supported conjugate in every completion sheet. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot
open scoped Pointwise
noncomputable section

variable {L V Q : Type} [Finite L] [Finite V] [Group Q] {E : L→L→Prop}
variable (X : Local E V) (o : V) (J : Subgroup (Artin E)) [J.FiniteIndex]
variable {A : Set (sites X o)}
variable (P : PreferredBasedCarrierModel X o J A)

abbrev preferredWallLabels := relativeRefined P.model

theorem preferred_restricted_loops_trivial
    (F : Set (Hyperplane (basedModel X J)))
    (vanishes : ∀ x∈A, ∀ H : Subgroup (Artin E),
      (∀ h∈H, (∃ y∈A, y.val=x.val*h) ∧
        Path (CutLocal.cut (basedModel X J) Fᶜ) (actionPoint X o (cosetSheetBase J) x) h
          (actionPoint X o (cosetSheetBase J) x)) → H=⊥)
    (v : P.model.W) :
    loops (LabelRestriction.sublocal (·∈F) (preferredWallLabels X o J P).Y) v=⊥ := by
  let Y := basedModel X J
  let Z := preferredWallLabels X o J P
  let R := LabelRestriction.sublocal (·∈F) Z.Y
  let H := (loops R v).map (relativeCutLabelHom Y F)
  obtain ⟨x,hx,place,stays⟩ := P.lifts v
  apply relative_restricted_loops_eq_bot_of_trivial_reading P.model F v
  exact vanishes x hx H (by
    intro h hh
    obtain ⟨g,read,rfl⟩ := hh
    have cut := relative_restricted_path_reads_in_cut P.model F read
    change Path (CutLocal.cut Y Fᶜ) (P.model.vertex v) (relativeCutLabelHom Y F g) (P.model.vertex v) at cut
    rw [place] at cut
    have path := LabelRestriction.extend_path (·∈F) Z.Y read
    exact ⟨stays _ (relative_peripheral_path_original P.model path),cut⟩)

theorem finite_completion_kernel_of_trivial_preferred_projection
    (F : Set (Hyperplane (basedModel X J)))
    (vanishes : ∀ x∈A, ∀ H : Subgroup (Artin E),
      (∀ h∈H, (∃ y∈A, y.val=x.val*h) ∧
        Path (CutLocal.cut (basedModel X J) Fᶜ) (actionPoint X o (cosetSheetBase J) x) h
          (actionPoint X o (cosetSheetBase J) x)) → H=⊥)
    (π : Artin (adj (basedModel X J))→*Q)
    (g h : Artin (adj (basedModel X J))) (supported : h∈Artin.inducedSubgroup (adj (basedModel X J)) (·∈F)) :
    letI : Finite P.model.W := P.finite
    let Z := preferredWallLabels X o J P
    g*h*g⁻¹∈(actionHom Z.Y).ker → g*h*g⁻¹∈(finiteLiftedHom Z.Y π).ker := by
  let _ : Finite P.model.W := P.finite
  let Z := preferredWallLabels X o J P
  dsimp only
  intro closed
  rw [mem_finite_completion_kernel]
  intro v
  have fix : g*h*g⁻¹∈pulledStabilizer Z.Y v := by
    change (actionHom Z.Y (g*h*g⁻¹)) v=v
    rw [show actionHom Z.Y (g*h*g⁻¹)=1 from closed]
    rfl
  let q := travel Z.Y g (v,1)
  have no_loops := preferred_restricted_loops_trivial X o J P F vanishes q.1
  have retract := LabelRestriction.retraction_of_conjugate_with_no_restricted_loop (·∈F) Z.Y v g h supported fix no_loops
  have first := congrArg Prod.fst ((fixed_tracks Z.Y v ⟨g*h*g⁻¹,fix⟩).2 1)
  have read : (travel Z.Y (g*h*g⁻¹) (v,1)).2=1 := congrArg Subtype.val retract
  exact ⟨first,by rw [read,map_one]⟩

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.finite_completion_kernel_of_trivial_preferred_projection
