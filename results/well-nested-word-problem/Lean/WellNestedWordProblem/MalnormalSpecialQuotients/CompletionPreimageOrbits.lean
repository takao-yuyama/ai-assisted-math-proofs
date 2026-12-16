import WellNestedWordProblem.MalnormalSpecialQuotients.CompletionTrackGeometry
import WellNestedWordProblem.MalnormalSpecialQuotients.EquivariantPreimageBanks
import WellNestedWordProblem.MalnormalSpecialQuotients.MatchedIntrinsicCompletionCovers

/-! The stabilizer of the chosen convex preimage component acts
with finitely many orbits on that component. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.Canonical

open scoped Pointwise
open WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.MalnormalSpecialQuotients.Development
noncomputable section

variable {L V : Type} [Finite V] [Fintype L] {E : L→L→Prop}
variable (X : Local E V) (o : V) (ir : ∀ a, ¬E a a)
variable (T : Set (Artin E)) (cvT : ArtinHull.Convex T)

local instance instMulActionSubtypeArtinMemSubgroupPulledStabilizer_wNMSQTCompletionPreimageOrbits : MulAction (pulledStabilizer X o) (Artin E) where
  smul h g := h.val*g
  one_smul g := one_mul g
  mul_smul h k g := mul_assoc h.val k.val g

local instance instMulActionSubtypeArtinMemSubgroupLoops_wNMSQTCompletionPreimageOrbits : MulAction (loops X o) (Artin E) where
  smul h g := h.val*g
  one_smul g := one_mul g
  mul_smul h k g := mul_assoc h.val k.val g

variable (P : Subgroup (pulledStabilizer X o)) (Q : Subgroup (loops X o))

abbrev preimageDeck := P⊓Q.comap (retraction X o)

private theorem stable_of_orbit_bank {G W : Type} [Group G] [MulAction G W]
    {K : Subgroup G} {F : Set W} (bank : HasOrbitBank K F)
    {h : G} (inside : h∈K) {x : W} (hx : x∈F) : h • x∈F := by
  obtain ⟨I,_,u,read⟩ := bank
  obtain ⟨i,g,rfl⟩ := read.symm ▸ hx
  exact read ▸ ⟨i,⟨h*g.val,K.mul_mem inside g.property⟩,mul_smul ..⟩

omit [Fintype L] in
theorem preimage_deck_orbit_bank (S : Set (Artin E)) (source : HasOrbitBank P S)
    (target : HasOrbitBank Q T) :
    HasOrbitBank (preimageDeck X o P Q) (S∩developedRetraction X o ⁻¹' T) := by
  apply equivariant_preimage_orbit_bank (retraction X o) (developedRetraction X o)
    (developed_retraction_equivariant X o) ?_ P Q S T source target
  intro u a b same
  exact Subtype.ext (mul_right_cancel same)

/-- One point remaining in the chosen track component forces the
entire component to be preserved by a member of the preimage deck. -/
theorem preimage_deck_preserves_component_at_point
    (S : Set (Artin E)) (source : HasOrbitBank P S) (target : HasOrbitBank Q T)
    (r : TrackPreimage X (o,1) T) :
    let C := S∩trackComponent X (o,1) T ir cvT r
    ∀ (g : pulledStabilizer X o),g∈preimageDeck X o P Q →
      ∀ x∈C,g • x∈C → g • C=C := by
  let K := preimageDeck X o P Q
  let Z := trackPreimageLocal X (o,1) T ir cvT
  let C := S∩trackComponent X (o,1) T ir cvT r
  have comp_keeps (g : pulledStabilizer X o) (hg : g∈K) (x : Artin E)
      (hx : x∈C) (after : g • x∈C) : ∀ y∈C, g • y∈C := by
    let lift (v : TrackPreimage X (o,1) T) : TrackPreimage X (o,1) T :=
      ⟨g • v.val,by
        change developedRetraction X o (g.val*v.val)∈T
        rw [developed_retraction_equivariant X o]
        exact stable_of_orbit_bank target hg.2 v.property⟩
    have transition (a : L) (v w : TrackPreimage X (o,1) T) (e : Z.edge a v w) : Z.edge a (lift v) (lift w) := by
      change g.val*w.val=g.val*v.val*gen E a
      change w.val=v.val*gen E a at e
      rw [e,mul_assoc]
    obtain ⟨v,eq,p₁,route₁⟩ := hx.2
    obtain ⟨z,eq',p₂,route₂⟩ := after.2
    rintro y ⟨ys,⟨w,rfl,p₃,route₃⟩⟩
    have road := reindexed_local_path Z Z id (fun _ _ => id) lift transition (route₁.reverse.append route₃)
    have starts : lift v=z := by
      apply Subtype.ext
      change g • v.val=z.val
      rw [eq,eq']
    rw [starts] at road
    exact ⟨stable_of_orbit_bank source hg.1 ys,⟨lift w,rfl,_,route₂.append road⟩⟩
  change ∀ g∈K,∀ x∈C,g • x∈C → g • C=C
  intro g hg x hx after
  apply Set.Subset.antisymm
  · rintro _ ⟨y,hy,rfl⟩
    exact comp_keeps g hg x hx after y hy
  · intro y hy
    have inv : g⁻¹ • (g • x)=x := inv_smul_smul ..
    have before := comp_keeps g⁻¹ (K.inv_mem hg) (g • x) after (inv.symm ▸ hx) y hy
    exact ⟨g⁻¹ • y,before,smul_inv_smul g y⟩

theorem convex_preimage_component_orbit_bank
    (S : Set (Artin E)) (source : HasOrbitBank P S) (target : HasOrbitBank Q T)
    (r : TrackPreimage X (o,1) T) :
    let C := S∩trackComponent X (o,1) T ir cvT r
    let K := preimageDeck X o P Q⊓MulAction.stabilizer (pulledStabilizer X o) C
    HasOrbitBank K C := by
  let U := S∩developedRetraction X o ⁻¹' T
  let K := preimageDeck X o P Q
  let C := S∩trackComponent X (o,1) T ir cvT r
  have bank : HasOrbitBank K U := preimage_deck_orbit_bank X o T P Q S source target
  apply orbit_bank_of_connected_region (P:=K) (S:=U) (C:=C) bank
  · rintro _ ⟨hs,v,rfl,_,_⟩
    exact ⟨hs,v.property⟩
  · intro g hg x hx after
    exact preimage_deck_preserves_component_at_point X o ir T cvT P Q S source target r g hg x hx after

end
end WellNestedWordProblem.MalnormalSpecialQuotients.Canonical

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.Canonical.preimage_deck_orbit_bank
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.Canonical.convex_preimage_component_orbit_bank
