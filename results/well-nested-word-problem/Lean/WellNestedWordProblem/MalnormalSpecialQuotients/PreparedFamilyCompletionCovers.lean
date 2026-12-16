import WellNestedWordProblem.MalnormalSpecialQuotients.PreferredCompletionNormalKernels
import WellNestedWordProblem.MalnormalSpecialQuotients.MatchedIntrinsicCompletionCovers

/-! The normal covers for a prepared family restrict to the
intrinsic boundary covers. Prescribed finite constraints are imposed
on the intrinsic return side before forming the ambient normal core. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge
open scoped Pointwise
noncomputable section

variable {L V Q : Type} [Finite L] [Finite V] [Group Q] {E : L→L→Prop}
variable (X : Local E V) (o : V)
local instance instMulActionSubtypeArtinMemSubgroupLoopsElemSites_wNMSQTPreparedFamilyCompletionCovers : MulAction (loops X o) (sites X o) := Development.deck X o

section
variable (J : Subgroup (Artin E)) [J.FiniteIndex] {A : Set (sites X o)}
variable (P : PreferredBasedCarrierModel X o J A)

abbrev boundaryStabilizer (A : Set (sites X o)) := MulAction.stabilizer (loops X o) A

abbrev preferredToBoundary : preferredBoundary X o J A→*boundaryStabilizer X o A :=
  Subgroup.inclusion inf_le_left

def preferredIntrinsicEquiv :
    preferredBoundary X o J A≃*loops (refined P.model.Y) P.base :=
  letI : Finite P.model.W := P.finite
  (preferredBoundaryLoopEquiv X o J P).trans (refinedEquiv P.model.Y P.base).symm

def inducedIntrinsicCompletionKernel (π : Artin (adj P.model.Y)→*Q) :
    Subgroup (boundaryStabilizer X o A) :=
  letI : Finite P.model.W := P.finite
  let K := (finiteLiftedHom (refined P.model.Y) π).ker.comap (loops (refined P.model.Y) P.base).subtype
  (K.comap (preferredIntrinsicEquiv X o J P).toMonoidHom).map (preferredToBoundary X o J)

theorem ambient_full_kernel_restricts_to_intrinsic_completion (π : Artin (adj P.model.Y)→*Q) :
    (deckCompletionFullKernel X o J P (π.comp (intrinsicLabelProjection P.model P.wall_injective))).comap
      (boundaryStabilizer X o A).subtype=inducedIntrinsicCompletionKernel X o J P π := by
  let _ : Finite P.model.W := P.finite
  let R := preferredCompletionFullAction X o J P (π.comp (intrinsicLabelProjection P.model P.wall_injective))
  let K := basedDeck X o J
  ext x
  constructor
  · intro h
    have inK : x.val∈K := by
      obtain ⟨z,hz,eq⟩ := h
      change z.val=x.val at eq
      rw [←eq]
      exact z.property
    let z : preferredBoundary X o J A := ⟨x.val,x.property,inK⟩
    refine ⟨z,?_,rfl⟩
    have reads := (mem_lifted_completion_kernel K R ⟨x.val,inK⟩).mp h
    exact (ambient_completion_on_preferred_boundary X o J P π z).mp reads
  · rintro ⟨z,hz,rfl⟩
    have reads := (ambient_completion_on_preferred_boundary X o J P π z).mpr hz
    exact (mem_lifted_completion_kernel K R ⟨z.val,z.property.2⟩).mpr reads

omit [J.FiniteIndex] in
theorem preferred_intrinsic_constraints_have_finite_return_quotient
    (given : FiniteIndexNormalSubgroup (boundaryStabilizer X o A)) :
    ∃ N : FiniteIndexNormalSubgroup (Artin (adj P.model.Y)),
      inducedIntrinsicCompletionKernel X o J P (QuotientGroup.mk' N.toSubgroup)≤given.toSubgroup := by
  let _ : Finite P.model.W := P.finite
  let e := preferredIntrinsicEquiv X o J P
  let back := (preferredToBoundary X o J).comp e.symm.toMonoidHom
  obtain ⟨N,small⟩ := intrinsic_completion_refines_boundary_kernel (refined P.model.Y) P.base (given.comap back)
  refine ⟨N,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  have member := small (show e x∈(finiteLiftedHom (refined P.model.Y)
      (QuotientGroup.mk' N.toSubgroup)).ker.comap (loops (refined P.model.Y) P.base).subtype from hx)
  change preferredToBoundary X o J (e.symm (e x))∈given.toSubgroup at member
  rwa [e.symm_apply_apply] at member

end

variable {I : Type} [Finite I] {R : I→Type} [∀ i, Group (R i)] [∀ i, Finite (R i)]
variable (A : I→Set (sites X o)) (J : I→Subgroup (Artin E)) [∀ i, (J i).FiniteIndex]
variable (P : ∀ i, PreferredBasedCarrierModel X o (J i) (A i))
variable (π : ∀ i, Artin (adj (P i).model.Y)→*R i)

theorem finite_normal_cover_of_prepared_carrier_family
    (ir : ∀ a, ¬E a a) (cv : ∀ i, Convex (metric X o) (A i))
    (b : I→sites X o) (inB : ∀ i, b i∈A i)
    (self : ∀ i (g : loops X o), (∀ k∈basedDeck X o (J i), (k*g) • A i≠A i) →
      TrivialBasedWallProjection X o (J i) (A i) (g • A i))
    (other : ∀ i j, i≠j → ∀ g : loops X o, TrivialBasedWallProjection X o (J i) (A i) (g • A j))
    (given : FiniteIndexNormalSubgroup (loops X o))
    (deep : ∀ j,
      let H := boundaryStabilizer X o (A j)
      let S := (inducedIntrinsicCompletionKernel X o (J j) (P j) (π j)).normalCore
      S≤given.toSubgroup.comap H.subtype ∧
        ∀ i, S≤(deckCompletionVertexKernel X o (J i) (P i)).normalCore.comap H.subtype) :
    ∃ N : FiniteIndexNormalSubgroup (loops X o), N.toSubgroup≤given.toSubgroup ∧
      ∀ j, N.toSubgroup.comap (boundaryStabilizer X o (A j)).subtype=
        (inducedIntrinsicCompletionKernel X o (J j) (P j) (π j)).normalCore := by
  let H (j : I) := boundaryStabilizer X o (A j)
  let K (j : I) := basedDeck X o (J j)
  let B (j : I) := deckCompletionVertexKernel X o (J j) (P j)
  let ν (j : I) := (π j).comp (intrinsicLabelProjection (P j).model (P j).wall_injective)
  let W (j : I) := deckCompletionFullKernel X o (J j) (P j) (ν j)
  let _ (j : I) : (W j).FiniteIndex := deck_completion_full_kernel_finite_index X o (J j) (P j) (ν j)
  have restriction (j : I) : (W j).comap (H j).subtype=
      inducedIntrinsicCompletionKernel X o (J j) (P j) (π j) :=
    ambient_full_kernel_restricts_to_intrinsic_completion X o (J j) (P j) (π j)
  have base (j : I) : W j≤B j := deck_completion_full_kernel_le_vertex_kernel X o (J j) (P j) (ν j)
  have closed (j : I) (k : loops X o) (hk : k∈K j) (x : loops X o) (hx : x∈W j) :
      k*x*k⁻¹∈W j := lifted_completion_kernel_closed_under_cover _ _ k hk x hx
  have no_return (i j : I) (g : loops X o) (different : ¬(i=j ∧ g∈(K i : Set (loops X o))*(H j : Set (loops X o))))
      (x : loops X o) (hx : x∈H j) (before : g*x*g⁻¹∈B i) : g*x*g⁻¹∈W i := by
    apply deck_completion_preserves_unpreferred_boundary_restriction
      X o (J i) (P i) (ν i) ir (A j) (cv j) (b j) (inB j) g x hx ?_ before
    by_cases same : i=j
    · subst j
      apply self i g
      intro k hk fixed
      have member : k*g∈H i := fixed
      exact different ⟨rfl,Set.mem_mul.mpr ⟨k⁻¹,(K i).inv_mem hk,k*g,member,inv_mul_cancel_left _ _⟩⟩
    · exact other i j same g
  have ready j :
      ((W j).comap (H j).subtype).normalCore≤given.toSubgroup.comap (H j).subtype ∧
      ∀ i, ((W j).comap (H j).subtype).normalCore≤(B i).normalCore.comap (H j).subtype := by
    rw [restriction j]
    exact deep j
  obtain ⟨N,below,exact_⟩ := simultaneous_completion_normal_covers H K B W given base closed no_return ready
  exact ⟨N,below,fun j => by rw [exact_ j,restriction j]⟩

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.finite_normal_cover_of_prepared_carrier_family
