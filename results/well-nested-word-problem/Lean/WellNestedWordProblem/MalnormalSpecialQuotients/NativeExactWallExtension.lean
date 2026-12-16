import WellNestedWordProblem.MalnormalSpecialQuotients.QuasiconvexWallExtension
import WellNestedWordProblem.MalnormalSpecialQuotients.CompletionAmbientOrbitBank

/-! An edge wall extends inside the actual native development.
Its sign is unchanged on the complete edge carrier, and the
extension subgroup has exactly the prescribed edge trace. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.Canonical

open WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex
open WellNestedWordProblem.CubicalGeometry.SquarePaths
noncomputable section

variable {L U V : Type} [Fintype L] [Finite U] [Finite V] {E : L→L→Prop}
variable (X : Local E U) (Y : Local E V) (o : U) (p : V)

local instance instMulActionSubtypeArtinMemSubgroupPulledStabilizer_wNMSQTNativeExactWallExtension : MulAction (pulledStabilizer X o) (Artin E) where
  smul h g := h.val*g
  one_smul h := one_mul h
  mul_smul g h t := mul_assoc g.val h.val t

local instance instMulActionSubtypeArtinMemSubgroupLoops_wNMSQTNativeExactWallExtension : MulAction (loops Y p) (Artin E) where
  smul h g := h.val*g
  one_smul h := one_mul h
  mul_smul g h t := mul_assoc g.val h.val t

set_option maxHeartbeats 760000 in
theorem native_development_extends_edge_cut_exactly
    (ir : ∀ a, ¬E a a) (symm : ∀ a b, E a b → E b a)
    (incl : sites X o⊆sites Y p) (inclLoop : loops X o≤loops Y p)
    (H : Subgroup (Artin E)) (inc : H≤loops X o)
    (C Q R : ℕ) (hyp : Rips.FourPoint (metric X o) C)
    (qc : SetConvex (metric X o) (ArtinHull.orbitSites X o H) Q)
    (B : Set (Artin E)) (near : ∀ d∈B,∃ h∈H,dist E d h≤R)
    (side : Artin E→Bool)
    (constant : ∀ {x y : Artin E},Step E x y → x∈sites X o → y∈sites X o →
      x∉B → y∉B → side x=side y)
    (stable : ∀ h∈H,∀ x∈sites X o,side (h*x)=side x) :
    ∃ (S : Set (Artin E)) (K : Subgroup (loops Y p)) (cut : sites Y p→Bool),
      1∈S ∧ S⊆sites Y p ∧ ArtinHull.Convex S ∧ HasOrbitBank K S ∧
      (∀ x : sites Y p,x.val∈sites X o → cut x=side x.val) ∧
      (∀ x y : sites Y p,Step E x.val y.val → x.val∉S → y.val∉S → cut x=cut y) ∧
      (∀ k∈K,∀ x y : sites Y p,y.val=k.val*x.val → cut y=cut x) ∧
      K.comap (Subgroup.inclusion inclLoop)=H.comap (loops X o).subtype := by
  classical
  let S₀ := sites Y p
  let A := ambientCompletionDeck X Y o p
  let embed := (pulledStabilizer X o).subtype
  let tag (g : Artin E) : Multiplicative ℤ := if side g then 1 else Multiplicative.ofAdd 1
  have restore (g : Artin E) : decide (tag g=1)=side g := by
    cases h : side g <;> simp [tag,h,show Multiplicative.ofAdd (1 : ℤ)≠1 from by decide]
  have convex : ArtinHull.Convex S₀ := fun _ x _ y _ close=>metric_convex Y p x y close
  obtain ⟨S,K,extended,base,inside,cv,le,bank,reads,avoids,invariant,trace⟩ :=
    quasiconvex_wall_extension_exact_on_original_sites X o ir symm H inc C Q R hyp qc B near tag
      (fun edge hx hy outX outY=>by
        unfold tag
        rw [constant edge hx hy outX outY])
      (fun k hk x hx=>by unfold tag;rw [stable k hk x hx]) S₀ convex incl A
      (ambient_completion_deck_has_orbit_bank X Y o p)
  let K' := (K.map embed).comap (loops Y p).subtype
  have member (h : loops Y p) : h∈K' ↔ ∃ k : K,k.val.val=h.val := by
    constructor
    · rintro ⟨k,hk,eq⟩
      exact ⟨⟨k,hk⟩,eq⟩
    · rintro ⟨k,eq⟩
      exact ⟨k.val,k.property,eq⟩
  let cut (x : sites Y p) : Bool := decide (extended x=1)
  have newBank : HasOrbitBank K' S := by
    obtain ⟨I,finite,u,eq⟩ := bank
    refine ⟨I,finite,u,?_⟩
    rw [←eq]
    ext z
    constructor
    · rintro ⟨i,k,rfl⟩
      obtain ⟨h,read⟩ := (member k.val).mp k.property
      exact ⟨i,h,by change h.val.val*u i=k.val.val*u i;rw [read]⟩
    · rintro ⟨i,k,rfl⟩
      have old : k.val.val∈loops Y p := le k.property
      let h : loops Y p := ⟨k.val.val,old⟩
      exact ⟨i,⟨h,(member h).mpr ⟨k,rfl⟩⟩,rfl⟩
  refine ⟨S,K',cut,base,inside,cv,newBank,?_,?_,?_,?_⟩
  · intro x hx
    change decide (extended x=1)=side x.val
    rw [reads x hx,restore]
  · exact fun x y edge hx hy=>by change decide (extended x=1)=decide (extended y=1);rw [avoids x y edge hx hy]
  · intro k hk x y eq
    obtain ⟨h,atH⟩ := (member k).mp hk
    change decide (extended y=1)=decide (extended x=1)
    rw [invariant _ h.property x y (atH.symm ▸ eq)]
  · have property := trace (fun k hk=>inclLoop k.property)
    ext h
    have eq : Subgroup.inclusion inclLoop h∈K' ↔ Subgroup.inclusion (loops_le X o) h∈K := by
      rw [member]
      constructor
      · rintro ⟨k,val⟩
        have read : k.val=Subgroup.inclusion (loops_le X o) h := Subtype.ext val
        exact read ▸ k.property
      · intro hk
        exact ⟨⟨Subgroup.inclusion (loops_le X o) h,hk⟩,rfl⟩
    exact eq.trans (SetLike.ext_iff.mp property h)

end
end WellNestedWordProblem.MalnormalSpecialQuotients.Canonical

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.Canonical.native_development_extends_edge_cut_exactly
