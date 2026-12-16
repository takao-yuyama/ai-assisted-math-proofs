import WellNestedWordProblem.MalnormalSpecialQuotients.PreparedFamilyCompletionCovers
import WellNestedWordProblem.MalnormalSpecialQuotients.MarkedBoundaryNormalCores

/-! Carry the common intrinsic return quotient on both sides of
a prescribed cubical boundary. With matching preferred models, the
normal ambient covers induce the same kernel on the marked edge group. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge
open scoped Pointwise
noncomputable section

variable {H L V : Type} [Group H] [Finite L] [Finite V] {E : L→L→Prop}
variable (X : Local E V) (o : V) (J : Subgroup (Artin E)) [J.FiniteIndex]
local instance instMulActionSubtypeArtinMemSubgroupLoopsElemSites_wNMSQTMatchedBoundaryNormalCovers : MulAction (loops X o) (sites X o) := Development.deck X o

structure PreparedMarkedBoundary where
  groupMap : H→*loops X o
  carrier : Set (sites X o)
  stabilizer : groupMap.range=MulAction.stabilizer (loops X o) carrier
  base : sites X o
  base_inside : base∈carrier
  convex : Convex (metric X o) carrier
  distinct : ∀ g : loops X o, (∀ k∈basedDeck X o J, (k*g) • carrier≠carrier) →
    TrivialBasedWallProjection X o J carrier (g • carrier)
  preferred : PreferredBasedCarrierModel X o J carrier

variable (B : PreparedMarkedBoundary (H:=H) X o J)

def intrinsicChartLabel (T : Subgroup H)
    (agrees : ∀ x : H, B.groupMap x∈basedDeck X o J ↔ x∈T) :
    T→*Artin (adj B.preferred.model.Y) :=
  letI : Finite B.preferred.model.W := B.preferred.finite
  let lift : T→*preferredBoundary X o J B.carrier := {
    toFun x := ⟨B.groupMap x.val,(B.stabilizer ▸ (show B.groupMap x.val∈B.groupMap.range from ⟨x.val,rfl⟩)),
      (agrees x.val).mpr x.property⟩
    map_one' := Subtype.ext (map_one B.groupMap)
    map_mul' x y := Subtype.ext (map_mul B.groupMap x.val y.val) }
  (loops (refined B.preferred.model.Y) B.preferred.base).subtype.comp
    ((preferredIntrinsicEquiv X o J B.preferred).toMonoidHom.comp lift)

variable {Q : Type} [Group Q] [Finite Q]

abbrev markedReturnKernel (π : Artin (adj B.preferred.model.Y)→*Q) :=
  deckCompletionFullKernel X o J B.preferred (π.comp (intrinsicLabelProjection B.preferred.model B.preferred.wall_injective))

def completionDepth (given : FiniteIndexNormalSubgroup (loops X o)) :
    FiniteIndexNormalSubgroup (loops X o) :=
  letI : Finite B.preferred.model.W := B.preferred.finite
  letI : (basedDeck X o J).FiniteIndex := inferInstanceAs (J.comap (loops X o).subtype).FiniteIndex
  let W := deckCompletionVertexKernel X o J B.preferred
  letI : W.FiniteIndex := lifted_completion_kernel_finite_index _ _
  given⊓FiniteIndexNormalSubgroup.ofSubgroup W.normalCore

def intrinsicDepth (given : FiniteIndexNormalSubgroup (loops X o)) :
    FiniteIndexNormalSubgroup (loops (refined B.preferred.model.Y) B.preferred.base) :=
  letI : Finite B.preferred.model.W := B.preferred.finite
  (completionDepth X o J B given).comap ((preferredBoundary X o J B.carrier).subtype.comp
    (preferredIntrinsicEquiv X o J B.preferred).symm.toMonoidHom)

omit [Finite Q] in
theorem marked_return_kernel_below_completion_depth
    (given : FiniteIndexNormalSubgroup (loops X o)) (π : Artin (adj B.preferred.model.Y)→*Q)
    (small : letI : Finite B.preferred.model.W := B.preferred.finite
      ((finiteLiftedHom (refined B.preferred.model.Y) π).ker.comap
        (loops (refined B.preferred.model.Y) B.preferred.base).subtype)≤
        (intrinsicDepth X o J B given).toSubgroup) :
    (markedReturnKernel X o J B π).comap B.groupMap≤(completionDepth X o J B given).toSubgroup.comap B.groupMap := by
  let _ : Finite B.preferred.model.W := B.preferred.finite
  let K := basedDeck X o J
  let e := preferredIntrinsicEquiv X o J B.preferred
  let q := π.comp (intrinsicLabelProjection B.preferred.model B.preferred.wall_injective)
  intro x hx
  have inK : B.groupMap x∈K := by
    obtain ⟨z,_,eq⟩ := hx
    exact eq ▸ z.property
  have inA : B.groupMap x∈MulAction.stabilizer (loops X o) B.carrier :=
    B.stabilizer ▸ (show B.groupMap x∈B.groupMap.range from ⟨x,rfl⟩)
  let h : preferredBoundary X o J B.carrier := ⟨B.groupMap x,inA,inK⟩
  have ready := (mem_lifted_completion_kernel K (preferredCompletionFullAction X o J B.preferred q)
    ⟨B.groupMap x,inK⟩).mp hx
  have intrinsic : (e h).val∈(finiteLiftedHom (refined B.preferred.model.Y) π).ker :=
    (ambient_completion_on_preferred_boundary X o J B.preferred π h).mp ready
  have needed := small (show e h∈(finiteLiftedHom (refined B.preferred.model.Y) π).ker.comap
    (loops (refined B.preferred.model.Y) B.preferred.base).subtype from intrinsic)
  change (e.symm (e h)).val∈(completionDepth X o J B given).toSubgroup at needed
  rwa [e.symm_apply_apply] at needed

omit [Finite Q] in
theorem marked_intrinsic_completion_membership (π : Artin (adj B.preferred.model.Y)→*Q)
    (T : Subgroup H) (agrees : ∀ x : H, B.groupMap x∈basedDeck X o J ↔ x∈T) (x : H) :
    letI : Finite B.preferred.model.W := B.preferred.finite
    x∈(markedReturnKernel X o J B π).comap B.groupMap ↔
      ∃ hx : x∈T, intrinsicChartLabel X o J B T agrees ⟨x,hx⟩∈(finiteLiftedHom (refined B.preferred.model.Y) π).ker := by
  let _ : Finite B.preferred.model.W := B.preferred.finite
  let K := basedDeck X o J
  let q := π.comp (intrinsicLabelProjection B.preferred.model B.preferred.wall_injective)
  let φ := preferredCompletionFullAction X o J B.preferred q
  let h (r : x∈T) : preferredBoundary X o J B.carrier :=
    ⟨B.groupMap x,B.stabilizer ▸ (show B.groupMap x∈B.groupMap.range from ⟨x,rfl⟩),(agrees x).mpr r⟩
  constructor
  · intro hx
    have inK : B.groupMap x∈K := by
      obtain ⟨z,_,eq⟩ := hx
      exact eq ▸ z.property
    let r := (agrees x).mp inK
    refine ⟨r,(ambient_completion_on_preferred_boundary X o J B.preferred π (h r)).mp ?_⟩
    exact (mem_lifted_completion_kernel K φ ⟨B.groupMap x,inK⟩).mp hx
  · rintro ⟨r,member⟩
    apply (mem_lifted_completion_kernel K φ ⟨B.groupMap x,(agrees x).mpr r⟩).mpr
    exact (ambient_completion_on_preferred_boundary X o J B.preferred π (h r)).mpr member

theorem marked_normal_cover_of_intrinsic_completion (ir : ∀ a, ¬E a a)
    (given : FiniteIndexNormalSubgroup (loops X o)) (π : Artin (adj B.preferred.model.Y)→*Q)
    (small : letI : Finite B.preferred.model.W := B.preferred.finite
      ((finiteLiftedHom (refined B.preferred.model.Y) π).ker.comap
        (loops (refined B.preferred.model.Y) B.preferred.base).subtype)≤
        (intrinsicDepth X o J B given).toSubgroup) :
    ∃ N : FiniteIndexNormalSubgroup (loops X o), N.toSubgroup≤given.toSubgroup ∧
      N.toSubgroup.comap B.groupMap=((markedReturnKernel X o J B π).comap B.groupMap).normalCore := by
  let q := π.comp (intrinsicLabelProjection B.preferred.model B.preferred.wall_injective)
  let K := basedDeck X o J
  let _ : (markedReturnKernel X o J B π).FiniteIndex :=
    deck_completion_full_kernel_finite_index X o J B.preferred q
  apply finite_normal_cover_induces_marked_boundary_kernel B.groupMap K
    (deckCompletionVertexKernel X o J B.preferred) (markedReturnKernel X o J B π) given
    (lifted_completion_kernel_closed_under_cover K (preferredCompletionFullAction X o J B.preferred q))
  · intro g outside x before
    have inA : B.groupMap x∈MulAction.stabilizer (loops X o) B.carrier :=
      B.stabilizer ▸ (show B.groupMap x∈B.groupMap.range from ⟨x,rfl⟩)
    apply deck_completion_preserves_unpreferred_boundary_restriction X o J B.preferred q
      ir B.carrier B.convex B.base B.base_inside g (B.groupMap x) inA ?_ before
    apply B.distinct g
    intro k hk fixed
    have mem' : k*g∈B.groupMap.range := B.stabilizer.symm ▸
      (show k*g∈MulAction.stabilizer (loops X o) B.carrier from fixed)
    exact outside (Set.mem_mul.mpr ⟨k⁻¹,K.inv_mem hk,k*g,mem',inv_mul_cancel_left _ _⟩)
  · exact (Subgroup.normalCore_le _).trans (marked_return_kernel_below_completion_depth X o J B given π small)

end

section

variable {H L M U V : Type} [Group H] [Finite L] [Finite M] [Finite U] [Finite V]
variable {E : L→L→Prop} {F : M→M→Prop}
variable (X : Local E U) (Y : Local F V) (o : U) (p : V)
variable (K : Subgroup (Artin E)) (J : Subgroup (Artin F)) [K.FiniteIndex] [J.FiniteIndex]
variable (A : PreparedMarkedBoundary (H:=H) X o K) (B : PreparedMarkedBoundary (H:=H) Y p J)

theorem compatible_normal_covers_of_matching_preferred_models
    (irX : ∀ a, ¬E a a) (irY : ∀ b, ¬F b b)
    (givenX : FiniteIndexNormalSubgroup (loops X o)) (givenY : FiniteIndexNormalSubgroup (loops Y p))
    (T : Subgroup H)
    (traceX : ∀ x : H, A.groupMap x∈basedDeck X o K ↔ x∈T)
    (traceY : ∀ x : H, B.groupMap x∈basedDeck Y p J ↔ x∈T)
    (labels : Hyperplane A.preferred.model.Y≃Hyperplane B.preferred.model.Y)
    (comm : ∀ a b, adj A.preferred.model.Y a b ↔ adj B.preferred.model.Y (labels a) (labels b))
    (vertices : A.preferred.model.W≃B.preferred.model.W)
    (points : vertices A.preferred.base=B.preferred.base)
    (edge : ∀ a u v, (refined A.preferred.model.Y).edge a u v ↔
      (refined B.preferred.model.Y).edge (labels a) (vertices u) (vertices v))
    (agrees : ∀ x : T, Artin.reindex labels (fun a b => (comm a b).mp)
      (intrinsicChartLabel X o K A T traceX x)=intrinsicChartLabel Y p J B T traceY x) :
    ∃ N : FiniteIndexNormalSubgroup (loops X o), N.toSubgroup≤givenX.toSubgroup ∧
      ∃ M : FiniteIndexNormalSubgroup (loops Y p), M.toSubgroup≤givenY.toSubgroup ∧
        N.toSubgroup.comap A.groupMap=M.toSubgroup.comap B.groupMap := by
  let _ : Finite A.preferred.model.W := A.preferred.finite
  let _ : Finite B.preferred.model.W := B.preferred.finite
  let D := refined A.preferred.model.Y
  let E' := refined B.preferred.model.Y
  let P := intrinsicDepth X o K A givenX
  let Q := intrinsicDepth Y p J B givenY
  let Q' : FiniteIndexNormalSubgroup (loops E' (vertices A.preferred.base)) :=
    points.symm ▸ Q
  obtain ⟨L',same,deepX,deepY⟩ := matched_intrinsic_completion_quotient (X:=D) (Y:=E')
    labels comm vertices edge A.preferred.base P Q'
  let π := QuotientGroup.mk' L'.toSubgroup
  let pull := Artin.reindex labels.symm (fun a b h => (comm (labels.symm a) (labels.symm b)).mpr
    (by simpa only [labels.apply_symm_apply] using h))
  have deepRight : ((finiteLiftedHom E' (π.comp pull)).ker.comap (loops E' B.preferred.base).subtype)≤Q.toSubgroup := by
    let D' := (finiteLiftedHom E' (π.comp pull)).ker
    have transport (w : B.preferred.model.W) (at_ : w=B.preferred.base) :
        D'.comap (loops E' w).subtype≤(at_.symm ▸ Q).toSubgroup →
        D'.comap (loops E' B.preferred.base).subtype≤Q.toSubgroup := by
      subst w
      exact id
    exact transport _ points deepY
  obtain ⟨N,belowX,left⟩ := marked_normal_cover_of_intrinsic_completion X o K A irX givenX π deepX
  obtain ⟨M,belowY,right⟩ := marked_normal_cover_of_intrinsic_completion Y p J B irY givenY (π.comp pull) deepRight
  refine ⟨N,belowX,M,belowY,?_⟩
  rw [left,right]
  apply congrArg Subgroup.normalCore
  ext x
  rw [marked_intrinsic_completion_membership X o K A π T traceX x,
    marked_intrinsic_completion_membership Y p J B (π.comp pull) T traceY x]
  apply exists_congr
  intro inside
  rw [←agrees ⟨x,inside⟩]
  exact (SetLike.ext_iff.mp same _).symm

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.compatible_normal_covers_of_matching_preferred_models
