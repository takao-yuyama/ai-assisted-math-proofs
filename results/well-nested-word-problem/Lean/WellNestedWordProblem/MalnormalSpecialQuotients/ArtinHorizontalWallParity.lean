import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinConnectedWallParity

/-! When an unturned bank meets a collar, no other bank in its
joined wall can meet that collar. Consequently the joined wall
restricts to exactly this bank's original sign. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Walls WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords
open WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts Relation
open scoped Classical
noncomputable section

variable {L V I : Type} {E : L→L→Prop} {X : Local E V} {o : V}
variable [Finite V] {δ M : ℕ}

variable (C : I→Set (sites X o)) (active : (a : L)→I→Index E a→Prop)
variable (ir : ∀ a,¬ E a a)
variable (convex : ∀ i,Convex (metric X o) (C i))
variable (overlap : ∀ {i j},i≠j → OverlapBound (metric X o) (C i) (C j) (4*δ) M)
variable (wide : WallOriginsSeparate X o (collarTurnThreshold δ (2*δ+1) M+2))

local notation "S" => (fun a=>selectedArtinCollarWallGeometry (ir a) δ M C (active a) convex overlap wide)
local notation "Classify" => (classifyNativeBank (fun a=>BankTurnGeometry.wallSetoid (S a)))
local notation "Sign" => (developedBankSign (X:=X) (o:=o))

private theorem reaches_flip {U : Type} {step : U→U→Prop} (sign : U→Bool) {u v : U}
    (path : ReflTransGen step u v) (changed : sign u≠sign v) :
    ∃ a b,step a b ∧ sign a≠sign b := by
  induction path with
  | refl => exact (changed rfl).elim
  | @tail a b _ edge ih =>
    by_cases same : sign a=sign b
    · exact ih (fun eq=>changed (eq.trans same))
    · exact ⟨a,b,edge,same⟩

theorem unturned_bank_is_unique_wall_bank_in_collar {a : L} {i : I}
    (localBack : (S a).NoBacktrackingAt i)
    (b v : ArtinNativeBank X o a) (unturned : ¬active a i b.1.val)
    (same : (S a).wallClass b=(S a).wallClass v)
    (touchB : (b.sites∩C i).Nonempty) (touchV : (v.sites∩C i).Nonempty) : b=v := by
  by_contra different
  obtain ⟨t,atB,_,atI⟩ := localBack ((S a).wall_class_eq_iff.mp same) different touchB touchV
  have selected : active a t.1 b.1.val := atB.1
  have actual : t.1=i := atI
  exact unturned (actual ▸ selected)

theorem artin_joined_horizontal_wall_parity_on_collar {a : L} {i : I}
    (localBack : (S a).NoBacktrackingAt i)
    (d : DevelopedEdge X o a) (s : Bool)
    (unturned : ¬active a i (QuotientGroup.mk d.initial.val))
    (touch : ((d.nativeBank s).sites∩C i).Nonempty)
    {x y : sites X o} (hx : x∈C i) (hy : y∈C i) :
    classParity Classify Sign (Classify (d.physicalWall,s)) x y=
      if developedArtinSign d.physicalWall x≠developedArtinSign d.physicalWall y then 1 else 0 := by
  apply class_parity_is_single_bank Classify Sign _ rfl
  intro v maps change_
  obtain ⟨u,w,step,crossed⟩ := reaches_flip (Sign v) (convex_artin_collar_unit_path (convex i) hx hy) change_
  have hit : ∃ (b : L) (e : DevelopedEdge X o b),e.initial∈C i ∧ e.terminal∈C i ∧
      v∈physicalSeparators Sign e.initial e.terminal := by
    obtain ⟨b,e,⟨init,last⟩|⟨init,last⟩⟩ := developed_metric_unit_is_native_edge step.2.2
    · exact ⟨b,e,init.symm ▸ step.1,last.symm ▸ step.2.1,init.symm ▸ last.symm ▸ crossed⟩
    · exact ⟨b,e,init.symm ▸ step.2.1,last.symm ▸ step.1,init.symm ▸ last.symm ▸ crossed.symm⟩
  obtain ⟨b,e,atX,atY,crossed⟩ := hit
  rw [developed_banks_separate_edge] at crossed
  have both : ∃ h : Bool,v=(e.physicalWall,h) := by
    rcases Set.mem_insert_iff.mp crossed with eq|other
    · exact ⟨true,eq⟩
    · exact ⟨false,Set.mem_singleton_iff.mp other⟩
  obtain ⟨h,rfl⟩ := both
  rw [classify_native_bank_of_edge,classify_native_bank_of_edge] at maps
  have eq : b=a := (Sigma.mk.inj_iff.mp (Option.some.inj maps)).1
  subst b
  have same : (S a).wallClass (d.nativeBank s)=(S a).wallClass (e.nativeBank h) :=
    (eq_of_heq (Sigma.mk.inj_iff.mp (Option.some.inj maps)).2).symm
  have pointIn : e.bankEndpoint h∈C i := by cases h <;> assumption
  have bankEq := unturned_bank_is_unique_wall_bank_in_collar C active ir convex overlap wide
    localBack (d.nativeBank s) (e.nativeBank h) unturned same touch
    ⟨e.bankEndpoint h,e.endpoint_on_own_bank h,pointIn⟩
  have read : (QuotientGroup.mk d.initial.val : Index E a)=QuotientGroup.mk e.initial.val :=
    congrArg (fun z : ArtinNativeBank X o a=>z.1.val) bankEq
  exact Prod.ext (congrArg (Sigma.mk a) read.symm) (congrArg (fun z : ArtinNativeBank X o a=>z.2) bankEq.symm)

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.artin_joined_horizontal_wall_parity_on_collar
