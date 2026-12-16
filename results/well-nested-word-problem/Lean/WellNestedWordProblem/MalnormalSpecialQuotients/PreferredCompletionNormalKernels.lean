import WellNestedWordProblem.MalnormalSpecialQuotients.BasedFamilyWallProjections
import WellNestedWordProblem.MalnormalSpecialQuotients.CompletionNormalCoreRestrictions
import WellNestedWordProblem.MalnormalSpecialQuotients.PreferredIntrinsicKernels

/-! Under wall projection, only the preferred elevation imposes
extra return conditions on the normal core of a finite completion. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.Canonical

variable {L V Q : Type} [Finite V] [Group Q] {E : L→L→Prop}

theorem finite_return_kernel_le_completed_vertex_kernel (Y : Local E V) (π : Artin E→*Q) :
    (finiteLiftedHom Y π).ker≤(actionHom Y).ker := by
  intro g hg
  change actionHom Y g=1
  apply Equiv.ext
  intro v
  obtain ⟨w,k,_,moves,read⟩ := all_tracks Y g v
  have eq := ((mem_finite_completion_kernel Y π g).mp hg v).1
  rw [read] at eq
  change w=v at eq
  rw [eq] at moves
  exact moves

end WellNestedWordProblem.MalnormalSpecialQuotients.Canonical

namespace WellNestedWordProblem.MalnormalSpecialQuotients

variable {G Q : Type} [Group G] [Group Q]

theorem mem_lifted_completion_kernel (K : Subgroup G) (φ : K→*Q) (x : K) :
    x.val∈φ.ker.map K.subtype ↔ φ x=1 := by
  constructor
  · rintro ⟨y,hy,eq⟩
    have eq' : y=x := Subtype.ext eq
    exact eq' ▸ hy
  · intro hg
    exact ⟨x,hg,rfl⟩

theorem lifted_completion_kernel_finite_index [Finite Q] (K : Subgroup G) [K.FiniteIndex] (φ : K→*Q) :
    (φ.ker.map K.subtype).FiniteIndex := by
  let _ : φ.ker.FiniteIndex := inferInstance
  refine ⟨?_⟩
  rw [Subgroup.index_map_subtype]
  exact Nat.mul_ne_zero (Subgroup.FiniteIndex.index_ne_zero (H:=φ.ker))
    (Subgroup.FiniteIndex.index_ne_zero (H:=K))

theorem lifted_completion_kernel_closed_under_cover (K : Subgroup G) (φ : K→*Q)
    (k : G) (hk : k∈K) (x : G) (hx : x∈φ.ker.map K.subtype) : k*x*k⁻¹∈φ.ker.map K.subtype := by
  obtain ⟨z,hz,rfl⟩ := hx
  let h : K := ⟨k,hk⟩
  exact ⟨h*z*h⁻¹,(inferInstance : φ.ker.Normal).conj_mem _ hz h,rfl⟩

namespace ArtinWall

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge
open scoped Pointwise
noncomputable section

variable {L V R : Type} [Finite L] [Finite V] [Group R] {E : L→L→Prop}
variable (X : Local E V) (o : V) (J : Subgroup (Artin E)) [J.FiniteIndex]
variable {A : Set (sites X o)} (P : PreferredBasedCarrierModel X o J A)
local instance instMulActionSubtypeArtinMemSubgroupLoopsElemSites_wNMSQTPreferredCompletionNormalKernels : MulAction (loops X o) (sites X o) := Development.deck X o

def preferredCompletionVertexAction :
    basedDeck X o J→*Equiv.Perm P.model.W :=
  letI : Finite P.model.W := P.finite
  (actionHom (preferredWallLabels X o J P).Y).comp (basedRefinedDeckLabel X o J)

def preferredCompletionFullAction (π : Artin (adj (basedModel X J))→*R) :
    basedDeck X o J→*Equiv.Perm (P.model.W×R) :=
  letI : Finite P.model.W := P.finite
  (finiteLiftedHom (preferredWallLabels X o J P).Y π).comp (basedRefinedDeckLabel X o J)

def deckCompletionVertexKernel : Subgroup (loops X o) :=
  (preferredCompletionVertexAction X o J P).ker.map (basedDeck X o J).subtype

def deckCompletionFullKernel (π : Artin (adj (basedModel X J))→*R) : Subgroup (loops X o) :=
  (preferredCompletionFullAction X o J P π).ker.map (basedDeck X o J).subtype

theorem deck_completion_full_kernel_le_vertex_kernel (π : Artin (adj (basedModel X J))→*R) :
    deckCompletionFullKernel X o J P π≤deckCompletionVertexKernel X o J P := by
  let _ : Finite P.model.W := P.finite
  apply Subgroup.map_mono
  exact fun _ h => finite_return_kernel_le_completed_vertex_kernel _ π h

theorem deck_completion_full_kernel_finite_index [Finite R] (π : Artin (adj (basedModel X J))→*R) :
    (deckCompletionFullKernel X o J P π).FiniteIndex := by
  let _ : Finite P.model.W := P.finite
  let _ : (basedDeck X o J).FiniteIndex := inferInstanceAs (J.comap (loops X o).subtype).FiniteIndex
  exact lifted_completion_kernel_finite_index _ _

theorem deck_completion_preserves_unpreferred_boundary_restriction
    (π : Artin (adj (basedModel X J))→*R)
    (ir : ∀ a, ¬E a a) (B : Set (sites X o)) (cvB : Convex (metric X o) B)
    (b : sites X o) (hb : b∈B)
    (g x : loops X o) (inside : x∈MulAction.stabilizer (loops X o) B)
    (vanishes : TrivialBasedWallProjection X o J A (g • B))
    (inVertex : g*x*g⁻¹∈deckCompletionVertexKernel X o J P) :
    g*x*g⁻¹∈deckCompletionFullKernel X o J P π := by
  let _ : Finite P.model.W := P.finite
  have closed : g*x*g⁻¹∈basedDeck X o J := by
    obtain ⟨y,_,eq⟩ := inVertex
    exact eq ▸ y.property
  let z : basedDeck X o J := ⟨g*x*g⁻¹,closed⟩
  have base : preferredCompletionVertexAction X o J P z=1 :=
    (mem_lifted_completion_kernel _ _ z).mp inVertex
  apply (mem_lifted_completion_kernel (basedDeck X o J) (preferredCompletionFullAction X o J P π) z).mpr
  exact completion_does_not_shrink_other_boundary X o J P ir B cvB b hb π g x inside closed vanishes base

theorem normal_completion_restricts_via_preferred_elevation
    (π : Artin (adj (basedModel X J))→*R)
    (ir : ∀ a, ¬E a a) (cvA : Convex (metric X o) A)
    (b : sites X o) (hb : b∈A)
    (vanishes : ∀ g : loops X o, (∀ k∈basedDeck X o J, (k*g) • A≠A) →
      TrivialBasedWallProjection X o J A (g • A)) :
    let H := MulAction.stabilizer (loops X o) A
    let W := deckCompletionFullKernel X o J P π
    let B := deckCompletionVertexKernel X o J P
    W.normalCore.comap H.subtype=B.normalCore.comap H.subtype⊓(W.comap H.subtype).normalCore := by
  let H := MulAction.stabilizer (loops X o) A
  let K := basedDeck X o J
  apply normal_core_restriction_of_trivial_other_returns H K
    (deckCompletionVertexKernel X o J P) (deckCompletionFullKernel X o J P π)
    (deck_completion_full_kernel_le_vertex_kernel X o J P π)
    (lifted_completion_kernel_closed_under_cover K (preferredCompletionFullAction X o J P π))
  intro g outside x inside h
  apply deck_completion_preserves_unpreferred_boundary_restriction X o J P π ir A cvA b hb g x inside ?_ h
  apply vanishes g
  intro k hk same
  have member : k*g∈H := same
  exact outside (Set.mem_mul.mpr ⟨k⁻¹,K.inv_mem hk,k*g,member,inv_mul_cancel_left _ _⟩)

end
end ArtinWall
end WellNestedWordProblem.MalnormalSpecialQuotients

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.normal_completion_restricts_via_preferred_elevation
