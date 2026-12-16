import WellNestedWordProblem.MalnormalSpecialQuotients.SignedBoundaryPullback
import WellNestedWordProblem.MalnormalSpecialQuotients.MatchedBoundaryNormalCovers
import WellNestedWordProblem.MalnormalSpecialQuotients.IntrinsicSquareReflection

/-! Matching preferred boundaries can be read in one Artin group
even if their local models contain different unused commutations.
A bound on short deck moves recognizes the commutations that
do occur in a two-edge path. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.Canonical

open WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot
noncomputable section

variable {L M U V : Type} {E : L → L → Prop} {F : M → M → Prop}
variable (X : Local E U) (Y : Local F V) (b : L ≃ M) (s : L → Bool) (f : U ≃ V)

theorem pulled_signed_step (a : L) (σ : Bool) (x y : U) :
    step (pulledBoundaryLocal Y b s f) σ a x y ↔
      step Y (if σ then s a else !(s a)) (b a) (f x) (f y) := by
  cases σ <;> cases h : s a <;> simp [step,pulledBoundaryLocal,chartEdge,h]

theorem common_relation_recognized_in_two_edge_paths
    (same : ∀ a x y,X.edge a x y ↔ (pulledBoundaryLocal Y b s f).edge a x y)
    (leftIr : ∀ a, ¬E a a) (rightIr : ∀ a, ¬F a a)
    (reflectX : ∀ {a c : L}, a≠c → ∀ {s t : Bool} {x y z w : U},
       step X s a x y → step X t c y z → step X t c x w → step X s a w z → ArtinWords.link E a c)
    (reflectY : ∀ {a c : M}, a≠c → ∀ {s t : Bool} {x y z w : V},
       step Y s a x y → step Y t c y z → step Y t c x w → step Y s a w z → ArtinWords.link F a c) :
    let Z := pulledBoundaryLocal Y b s f
    let F' := pulledBoundaryRelation F b
    (∀ (d e : L × Bool) {x y z : U},step X d.2 d.1 x y → step X e.2 e.1 y z →
      ArtinWords.link (commonBoundaryRelation E F') d.1 e.1 → ArtinWords.link E d.1 e.1) ∧
    (∀ (d e : L × Bool) {x y z : U},step Z d.2 d.1 x y → step Z e.2 e.1 y z →
      ArtinWords.link (commonBoundaryRelation E F') d.1 e.1 → ArtinWords.link F' d.1 e.1) := by
  let Z := pulledBoundaryLocal Y b s f
  let F' := pulledBoundaryRelation F b
  have steps (d : L × Bool) (x y : U) : step X d.2 d.1 x y ↔ step Z d.2 d.1 x y := by
    cases h : d.2
    · exact same d.1 y x
    · exact same d.1 x y
  have toX (d e : L × Bool) {x y z : U}
      (xy : step X d.2 d.1 x y) (yz : step X e.2 e.1 y z)
      (rel : ArtinWords.link F' d.1 e.1) : ArtinWords.link E d.1 e.1 := by
    obtain ⟨w,one,two⟩ := square_move Z d e rel ((steps d x y).mp xy) ((steps e y z).mp yz)
    have ne : d.1≠e.1 := by
      intro same
      exact rel.elim (fun h=>rightIr _ (same ▸ h)) (fun h=>rightIr _ (same ▸ h))
    exact reflectX ne xy yz ((steps e x w).mpr one) ((steps d w z).mpr two)
  have toY (d e : L × Bool) {x y z : U}
      (xy : step Z d.2 d.1 x y) (yz : step Z e.2 e.1 y z)
      (rel : ArtinWords.link E d.1 e.1) : ArtinWords.link F' d.1 e.1 := by
    obtain ⟨w,one,two⟩ := square_move X d e rel ((steps d x y).mpr xy) ((steps e y z).mpr yz)
    have ne : b d.1≠b e.1 := by
      intro eq
      have same := b.injective eq
      exact rel.elim (fun h=>leftIr _ (same ▸ h)) (fun h=>leftIr _ (same ▸ h))
    exact reflectY ne ((pulled_signed_step Y b s f ..).mp xy)
      ((pulled_signed_step Y b s f ..).mp yz) ((pulled_signed_step Y b s f ..).mp ((steps e x w).mp one))
      ((pulled_signed_step Y b s f ..).mp ((steps d w z).mp two))
  refine ⟨?_,?_⟩
  · intro d e x y z xy yz rel
    rcases rel with ((h|h)|(h|h))
    · exact .inl h
    · exact toX d e xy yz (.inl h)
    · exact .inr h
    · exact toX d e xy yz (.inr h)
  · intro d e x y z xy yz rel
    rcases rel with ((h|h)|(h|h))
    · exact toY d e xy yz (.inl h)
    · exact .inl h
    · exact toY d e xy yz (.inr h)
    · exact .inr h

end
end WellNestedWordProblem.MalnormalSpecialQuotients.Canonical

namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords
noncomputable section

variable {H L M U V : Type} [Group H] [Finite L] [Finite M] [Finite U] [Finite V]
variable {E : L → L → Prop} {F : M → M → Prop}
variable (X : Local E U) (Y : Local F V) (o : U) (p : V)
variable (K : Subgroup (Artin E)) (J : Subgroup (Artin F)) [K.FiniteIndex] [J.FiniteIndex]
variable (A : PreparedMarkedBoundary (H:=H) X o K) (B : PreparedMarkedBoundary (H:=H) Y p J)

set_option maxHeartbeats 1600000 in
theorem compatible_normal_covers_of_signed_boundaries_with_short_loop_control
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
    ∃ N : FiniteIndexNormalSubgroup (loops X o), N.toSubgroup≤givenX.toSubgroup ∧
      ∃ M : FiniteIndexNormalSubgroup (loops Y p), M.toSubgroup≤givenY.toSubgroup ∧
        N.toSubgroup.comap A.groupMap=M.toSubgroup.comap B.groupMap := by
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
  obtain ⟨N',belowX,readX⟩ :=
    marked_normal_cover_of_intrinsic_completion X o K A irX givenX (π.comp φ) leftDepth
  obtain ⟨M',belowY,readY⟩ :=
    marked_normal_cover_of_intrinsic_completion Y p J B irY givenY (π.comp ψ) deepRight
  refine ⟨N',belowX,M',belowY,?_⟩
  rw [readX,readY]
  apply congrArg Subgroup.normalCore
  ext x
  rw [marked_intrinsic_completion_membership X o K A (π.comp φ) T traceX x,
    marked_intrinsic_completion_membership Y p J B (π.comp ψ) T traceY x]
  apply exists_congr
  intro inside
  exact sameReturn _ _ (agrees ⟨x,inside⟩)

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.compatible_normal_covers_of_signed_boundaries_with_short_loop_control
