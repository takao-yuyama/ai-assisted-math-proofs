import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinRobustWallCuts
import WellNestedWordProblem.MalnormalSpecialQuotients.WallCarrierAction
import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinOrbitMetric

/-! A native Artin wall has a distinguished positive side:
the origins of its positive edges all lie on the other side.
Normalizing at an origin makes the signs equivariant. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.Geometry.Walls
open scoped Pointwise
noncomputable section

variable {L : Type} {E : L → L → Prop}

def coorientedNativeSign (w : PhysicalWall E) (x : Artin E) : Bool :=
  Bool.xor (nativeArtinSign w x) (nativeArtinSign w w.2.out)

theorem cooriented_native_separation (w : PhysicalWall E) (x y : Artin E) :
    coorientedNativeSign w x≠coorientedNativeSign w y ↔ nativeArtinSign w x≠nativeArtinSign w y := by
  unfold coorientedNativeSign
  cases nativeArtinSign w x <;> cases nativeArtinSign w y <;> cases nativeArtinSign w w.2.out <;> decide

private theorem xor_matches_of_neq_iff (a b c d : Bool) (same : (a≠b) ↔ (c≠d)) :
    Bool.xor a b=Bool.xor c d := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

private theorem sign_on_other_side {a b s : Bool} (apart : a≠b) (here : a≠s) : b=s := by
  cases a <;> cases b <;> cases s <;> simp_all

theorem cooriented_native_sign_translate (ir : ∀ a,¬E a a)
    (g : Artin E) (w : PhysicalWall E) (x : Artin E) :
    coorientedNativeSign (g • w) (g*x)=coorientedNativeSign w x := by
  obtain ⟨a,c⟩ := w
  let q := translateIndex E a g c
  have lifted : (QuotientGroup.mk (g*c.out) : Index E a)=q := by
    rw [←translate_index_mk]
    exact congrArg (translateIndex E a g) (Quotient.out_eq c)
  have same : physicalSide E a q (g*c.out)=physicalSide E a q q.out :=
    physical_side_constant_on_link_coset E a q (ir a) (lifted.trans (Quotient.out_eq q).symm)
  have sep := physical_separation_translate a g c x c.out
  change (physicalSide E a q (g*x)≠physicalSide E a q (g*c.out)) ↔ _ at sep
  rw [same] at sep
  change Bool.xor (physicalSide E a q (g*x)) (physicalSide E a q q.out)=
    Bool.xor (physicalSide E a c x) (physicalSide E a c c.out)
  exact xor_matches_of_neq_iff _ _ _ _ sep

variable {V : Type} (X : Local E V) (o : V)
local instance instMulActionSubtypeArtinMemSubgroupLoopsElemSites_wNMSQTNativeOrientedWallFamily : MulAction (loops X o) (sites X o) := Development.deck X o
attribute [local instance] deckWallAction

abbrev NativeCarrierWall := {w : PhysicalWall E // wallCuts (X:=X) (o:=o) w Set.univ}

@[instance_reducible] def nativeCarrierWallAction : MulAction (loops X o) (NativeCarrierWall X o) where
  smul g w := ⟨g • w.val,by
    have cut := (wall_cuts_deck_translate X o g w.val Set.univ).mpr w.property
    rwa [Set.smul_set_univ] at cut⟩
  one_smul w := Subtype.ext (one_smul _ w.val)
  mul_smul g h w := Subtype.ext (mul_smul _ _ w.val)

def nativeCarrierSign (w : NativeCarrierWall X o) (x : sites X o) : Bool := coorientedNativeSign w.val x.val

theorem native_carrier_sign_natural (ir : ∀ a, ¬E a a) (g : loops X o) (w : NativeCarrierWall X o) (x : sites X o) :
    letI := nativeCarrierWallAction X o
    nativeCarrierSign X o (g • w) (g • x)=nativeCarrierSign X o w x :=
  cooriented_native_sign_translate ir g.val w.val x.val

theorem native_carrier_separators_finite (x y : sites X o) :
    (physicalSeparators (nativeCarrierSign X o) x y).Finite := by
  apply ((finitely_many_native_artin_separators x.val y.val).preimage
    (show Function.Injective (Subtype.val : NativeCarrierWall X o → PhysicalWall E) from Subtype.val_injective).injOn).subset
  intro w hw
  exact (cooriented_native_separation w.val x.val y.val).mp hw

theorem native_carrier_separator_count (x y : sites X o) :
    (physicalSeparators (nativeCarrierSign X o) x y).ncard=
      (physicalSeparators (nativeArtinSign (E:=E)) x.val y.val).ncard := by
  have eq : Subtype.val '' physicalSeparators (nativeCarrierSign X o) x y=
      physicalSeparators (nativeArtinSign (E:=E)) x.val y.val := by
    ext w
    constructor
    · rintro ⟨u,sep,rfl⟩
      exact (cooriented_native_separation u.val x.val y.val).mp sep
    · intro apart
      have cuts : wallCuts (X:=X) (o:=o) w Set.univ := by
        intro b
        have diff : nativeArtinSign w x.val≠nativeArtinSign w y.val := apart
        by_cases side : nativeArtinSign w x.val=b
        · exact ⟨x,Set.mem_univ _,side⟩
        · exact ⟨y,Set.mem_univ _,sign_on_other_side diff side⟩
      exact ⟨⟨w,cuts⟩,(cooriented_native_separation w x.val y.val).mpr apart,rfl⟩
  rw [←eq,Set.ncard_image_of_injective _ Subtype.val_injective]

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.native_carrier_sign_natural
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.native_carrier_separator_count
