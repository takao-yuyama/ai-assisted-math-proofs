import WellNestedWordProblem.MalnormalSpecialQuotients.MatchedSignedCommonBoundaryCovers

/-! Choose the two finite completion maps together, before taking
ambient normal cores. This allows the same boundary kernel to be
used when several incidences occur at one vertex. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords
noncomputable section

variable {H L M U V : Type} [Group H] [Finite L] [Finite M] [Finite U] [Finite V]
variable {E : L → L → Prop} {F : M → M → Prop}
variable (X : Local E U) (Y : Local F V) (o : U) (p : V)
variable (K : Subgroup (Artin E)) (J : Subgroup (Artin F)) [K.FiniteIndex] [J.FiniteIndex]
variable (A : PreparedMarkedBoundary (H:=H) X o K) (B : PreparedMarkedBoundary (H:=H) Y p J)

set_option maxHeartbeats 1600000 in
theorem common_intrinsic_return_kernels_of_signed_boundaries
    (irX : ∀ a, ¬E a a) (irY : ∀ b, ¬F b b)
    (shortX : ∀ {v : A.preferred.model.W} {g : Artin E},
      Path A.preferred.model.Y v g v → size E g≤4 → g=1)
    (shortY : ∀ {v : B.preferred.model.W} {g : Artin F},
      Path B.preferred.model.Y v g v → size F g≤4 → g=1)
    (givenX : FiniteIndexNormalSubgroup (loops X o)) (givenY : FiniteIndexNormalSubgroup (loops Y p))
    (T : Subgroup H)
    (traceX : ∀ x : H, A.groupMap x∈basedDeck X o K ↔ x∈T)
    (traceY : ∀ x : H, B.groupMap x∈basedDeck Y p J ↔ x∈T)
    (labels : Hyperplane A.preferred.model.Y ≃ Hyperplane B.preferred.model.Y)
    (signs : Hyperplane A.preferred.model.Y → Bool)
    (vertices : A.preferred.model.W ≃ B.preferred.model.W)
    (points : vertices A.preferred.base = B.preferred.base)
    (edge : ∀ a u v, (refined A.preferred.model.Y).edge a u v ↔
      chartEdge (refined B.preferred.model.Y) (labels a) (signs a) (vertices u) (vertices v))
    (agrees : let R := adj A.preferred.model.Y
      let S := adj B.preferred.model.Y
      let S' := pulledBoundaryRelation S labels
      let φ := toCommonBoundaryLeft (E:=R) (F:=S')
      let ψ := (toCommonBoundaryRight (E:=R) (F:=S')).comp
        (pulledBoundaryArtinEquiv (F:=S) labels signs).symm.toMonoidHom
      ∀ x : T, φ (intrinsicChartLabel X o K A T traceX x)=ψ (intrinsicChartLabel Y p J B T traceY x)) :
    ∃ (C : Type) (gr : Group C) (_ : Finite C),
      letI := gr
      ∃ (πX : Artin (adj A.preferred.model.Y) →* C) (πY : Artin (adj B.preferred.model.Y) →* C),
        (markedReturnKernel X o K A πX).comap A.groupMap =
          (markedReturnKernel Y p J B πY).comap B.groupMap ∧
        (markedReturnKernel X o K A πX).comap A.groupMap ≤
          (completionDepth X o K A givenX).toSubgroup.comap A.groupMap ∧
        (markedReturnKernel Y p J B πY).comap B.groupMap ≤
          (completionDepth Y p J B givenY).toSubgroup.comap B.groupMap := by
  let _ : Finite A.preferred.model.W := A.preferred.finite
  let _ : Finite B.preferred.model.W := B.preferred.finite
  let D := refined A.preferred.model.Y
  let D' := refined B.preferred.model.Y
  let R := adj A.preferred.model.Y
  let S := adj B.preferred.model.Y
  let S' := pulledBoundaryRelation S labels
  let φ := toCommonBoundaryLeft (E:=R) (F:=S')
  let ψ := (toCommonBoundaryRight (E:=R) (F:=S')).comp
    (pulledBoundaryArtinEquiv (F:=S) labels signs).symm.toMonoidHom
  let P := intrinsicDepth X o K A givenX
  let Q := intrinsicDepth Y p J B givenY
  let Q' : FiniteIndexNormalSubgroup (loops D' (vertices A.preferred.base)) := points.symm ▸ Q
  obtain ⟨left,right⟩ := common_relation_recognized_in_two_edge_paths D D' labels signs vertices edge
    (fun a=>irX (DoubleDot.color A.preferred.model.Y a)) (fun a=>irY (DoubleDot.color B.preferred.model.Y a))
    (by
      intro a b ne s t x y z w e₁ e₂ e₃ e₄
      exact intrinsic_commutation_reflected_by_short_loops A.preferred.model.Y shortX ne e₁ e₂ e₃ e₄)
    (by
      intro a b ne s t x y z w e₁ e₂ e₃ e₄
      exact intrinsic_commutation_reflected_by_short_loops B.preferred.model.Y shortY ne e₁ e₂ e₃ e₄)
  obtain ⟨N,leftDepth,rightDepth,sameReturn⟩ :=
    common_signed_boundary_completion_finite_quotient D' labels signs vertices D A.preferred.base P Q' edge left right
  let π := QuotientGroup.mk' N.toSubgroup
  have deepRight : (finiteLiftedHom D' (π.comp ψ)).ker.comap (loops D' B.preferred.base).subtype≤Q.toSubgroup := by
    let L' := (finiteLiftedHom D' (π.comp ψ)).ker
    have transport (w : B.preferred.model.W) (at_ : w=B.preferred.base) :
        L'.comap (loops D' w).subtype≤(at_.symm ▸ Q).toSubgroup →
        L'.comap (loops D' B.preferred.base).subtype≤Q.toSubgroup := by
      subst w
      exact id
    exact transport _ points rightDepth
  refine ⟨_,inferInstance,inferInstance,π.comp φ,π.comp ψ,?_,
    marked_return_kernel_below_completion_depth X o K A givenX (π.comp φ) leftDepth,
    marked_return_kernel_below_completion_depth Y p J B givenY (π.comp ψ) deepRight⟩
  ext x
  rw [marked_intrinsic_completion_membership X o K A (π.comp φ) T traceX x,
    marked_intrinsic_completion_membership Y p J B (π.comp ψ) T traceY x]
  apply exists_congr
  intro inside
  exact sameReturn _ _ (agrees ⟨x,inside⟩)

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.common_intrinsic_return_kernels_of_signed_boundaries
