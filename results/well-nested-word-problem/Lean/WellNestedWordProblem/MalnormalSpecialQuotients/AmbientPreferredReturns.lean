import WellNestedWordProblem.MalnormalSpecialQuotients.PreparedCommonBasedCarrier
import WellNestedWordProblem.MalnormalSpecialQuotients.VertexKernelsFromMarkedReturns

/-! Transport the return subgroups of a preferred completion
to the surrounding vertex group. A conjugated boundary can
use any of the finitely many elevations of the original edge. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge
open scoped Pointwise
noncomputable section

variable {A H L V Q : Type} [Group A] [Group H] [Finite L] [Finite V] [Group Q] [Finite Q]
variable {E : L → L → Prop} (X : Local E V) (o : V)
variable (M : Subgroup A) (f : M ≃* loops X o)
local instance instMulActionSubtypeArtinMemSubgroupLoopsElemSites_wNMSQTAmbientPreferredReturns : MulAction (loops X o) (sites X o) := Development.deck X o

def deckMapIntoVertex : loops X o →* A := M.subtype.comp f.symm.toMonoidHom

omit [Finite L] [Finite V] in
theorem deck_map_into_vertex_injective : Function.Injective (deckMapIntoVertex X o M f) :=
  M.subtype_injective.comp f.symm.injective

omit [Finite L] [Finite V] in
theorem deck_map_value (x : M) : deckMapIntoVertex X o M f (f x)=x.val :=
  congrArg Subtype.val (f.symm_apply_apply x)

theorem finite_index_of_ambient_deck_kernel [M.FiniteIndex] (W : Subgroup (loops X o)) [W.FiniteIndex] :
    (W.map (deckMapIntoVertex X o M f)).FiniteIndex := by
  rw [deckMapIntoVertex,←Subgroup.map_map]
  let _ : (W.map f.symm.toMonoidHom).FiniteIndex := Subgroup.FiniteIndex.map_of_surjective W f.symm.surjective
  refine ⟨?_⟩
  rw [Subgroup.index_map_subtype]
  exact Nat.mul_ne_zero (Subgroup.FiniteIndex.index_ne_zero (H:=W.map f.symm.toMonoidHom))
    (Subgroup.FiniteIndex.index_ne_zero (H:=M))

variable (J : Subgroup (Artin E)) [J.FiniteIndex]
variable (B : PreparedMarkedBoundary (H:=H) X o J)
variable (π : Artin (adj B.preferred.model.Y) →* Q)

abbrev vertexCompletionPreKernel :=
  (deckCompletionVertexKernel X o J B.preferred).map (deckMapIntoVertex X o M f)

abbrev vertexCompletionReturnKernel :=
  (markedReturnKernel X o J B π).map (deckMapIntoVertex X o M f)

abbrev basedAmbientDeck := (basedDeck X o J).map (deckMapIntoVertex X o M f)

omit [Finite Q] in
theorem vertex_completion_return_kernel_closed (k : A) (hk : k∈basedAmbientDeck X o M f J)
    (x : A) (hx : x∈vertexCompletionReturnKernel X o M f J B π) :
    k*x*k⁻¹∈vertexCompletionReturnKernel X o M f J B π := by
  obtain ⟨k,hk,rfl⟩ := hk
  obtain ⟨x,hx,rfl⟩ := hx
  let R := π.comp (intrinsicLabelProjection B.preferred.model B.preferred.wall_injective)
  exact ⟨k*x*k⁻¹,lifted_completion_kernel_closed_under_cover _ (preferredCompletionFullAction X o J B.preferred R)
    k hk x hx,by rw [map_mul,map_mul,map_inv]⟩

variable {D : Type} [MulAction A D]
variable (S : D → Set (sites X o))

omit [Finite Q] in
theorem preserve_other_elevation_in_ambient_vertex
    (ir : ∀ a, ¬E a a)
    (keeps : ∀ (k : M) (d : D), S (k.val • d)=f k • S d)
    (convex : ∀ d, Convex (metric X o) (S d)) (root : ∀ d, (S d).Nonempty)
    {a : A} {d : D} (fixes : a • d=d)
    (ready : a∈vertexCompletionPreKernel X o M f J B)
    (elevation : ∃ (r : D) (g : M), g.val • r=d ∧
      TrivialBasedWallProjection X o J B.carrier (f g • S r)) :
    a∈vertexCompletionReturnKernel X o M f J B π := by
  obtain ⟨x,hx,rfl⟩ := ready
  obtain ⟨r,g,atD,killed⟩ := elevation
  obtain ⟨b,hb⟩ := root r
  let k := f.symm x
  have fixS : x • S d=S d := by
    have h := keeps k d
    change S (deckMapIntoVertex X o M f x • d)=_ at h
    rw [fixes,f.apply_symm_apply] at h
    exact h.symm
  let y := (f g)⁻¹*x*f g
  have atS : y∈MulAction.stabilizer (loops X o) (S r) := by
    have h := keeps g r
    rw [atD] at h
    change ((f g)⁻¹*x*f g) • S r=S r
    rw [mul_smul,mul_smul,←h,fixS,h,inv_smul_smul]
  have value : f g*y*(f g)⁻¹=x := by dsimp [y]; group
  let R := π.comp (intrinsicLabelProjection B.preferred.model B.preferred.wall_injective)
  have read := deck_completion_preserves_unpreferred_boundary_restriction X o J B.preferred
    R ir (S r) (convex r) b hb (f g) y atS killed (value.symm ▸ hx)
  exact ⟨x,value ▸ read,rfl⟩


theorem return_trace_of_ambient_deck_kernel
    {E₀ : Type} [Group E₀] (η : E₀→*A) (T : Subgroup E₀) (exact_ : M.comap η=T)
    (η₀ : T →* loops X o) (read : ∀ h : T, deckMapIntoVertex X o M f (η₀ h)=η h.val)
    (W : Subgroup (loops X o)) :
    (W.map (deckMapIntoVertex X o M f)).comap η = (W.comap η₀).map T.subtype := by
  ext h
  constructor
  · rintro ⟨w,mem,eq⟩
    have hM : h∈M.comap η := by
      change η h∈M
      rw [←eq]
      exact (f.symm w).property
    let x : T := ⟨h,exact_ ▸ hM⟩
    have same : η₀ x=w := deck_map_into_vertex_injective X o M f ((read x).trans eq.symm)
    refine ⟨x,?_ ,rfl⟩
    change η₀ x∈W
    rwa [same]
  · rintro ⟨t,ht,rfl⟩
    exact ⟨η₀ t,ht,read t⟩

theorem return_trace_below_ambient_normal_kernel
    {E₀ : Type} [Group E₀] (η : E₀→*A) (T : Subgroup E₀)
    (η₀ : T →* loops X o) (read : ∀ h : T, deckMapIntoVertex X o M f (η₀ h)=η h.val)
    (W : Subgroup (loops X o)) (N : FiniteIndexNormalSubgroup A)
    (small : W.comap η₀≤(N.comap (deckMapIntoVertex X o M f)).toSubgroup.comap η₀) :
    (W.comap η₀).map T.subtype≤N.toSubgroup.comap η := by
  rintro _ ⟨t,ht,rfl⟩
  change η t.val∈N.toSubgroup
  rw [←read t]
  exact small ht

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.preserve_other_elevation_in_ambient_vertex
