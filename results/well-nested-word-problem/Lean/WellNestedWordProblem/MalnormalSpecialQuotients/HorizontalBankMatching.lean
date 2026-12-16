import WellNestedWordProblem.MalnormalSpecialQuotients.OuterCollarHorizontalTraces

/-! Match the doubled banks in a collar to exactly the physical walls
selected to remain horizontal on that collar. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Walls WellNestedWordProblem.Geometry.TriangleCore
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts
open scoped Classical
noncomputable section

variable {L V I K : Type} {E : L→L→Prop} {X : Local E V} {o : V}
variable [Finite V] {δ M : ℕ}
variable (C : I→Set (sites X o)) (active : (a : L)→I→Index E a→Prop)
variable (ir : ∀ a,¬E a a)
variable (convex : ∀ i,Convex (metric X o) (C i))
variable (overlap : ∀ {i j},i≠j → OverlapBound (metric X o) (C i) (C j) (4*δ) M)
variable (wide : WallOriginsSeparate X o (collarTurnThreshold δ (2*δ+1) M+2))

local notation "S" => (fun a=>selectedArtinCollarWallGeometry (ir a) δ M C (active a) convex overlap wide)
local notation "Classify" => (classifyNativeBank (fun a=>BankTurnGeometry.wallSetoid (S a)))
local notation "Joined" => (ArtinBankWallType (fun a=>BankTurnGeometry.wallSetoid (S a)))
local notation "Side" => (artinOuterWallSide C active ir convex overlap wide)

variable (i : I) (p : K↪PhysicalWall E) (order : K→Equiv.Perm Bool)
variable (occupied : ∀ k,∃ (a : L) (d : DevelopedEdge X o a),d.initial∈C i ∧ d.terminal∈C i ∧ d.physicalWall=p k)
variable (retained : ∀ (a : L) (d : DevelopedEdge X o a),¬active a i (QuotientGroup.mk d.initial.val) ↔
  d.physicalWall∈Set.range p)

omit [Finite V] in
private theorem bank_follows_own_endpoint {a : L} (e : DevelopedEdge X o a)
    (h₁ : e.initial∈C i) (h₂ : e.terminal∈C i) (b : Bool) :
    ((e.nativeBank b).sites∩C i).Nonempty := by
  refine ⟨e.bankEndpoint b,e.endpoint_on_own_bank b,?_⟩
  cases b
  · exact h₂
  · exact h₁

include occupied retained in
def horizontalBankEmbedding (back : ∀ a j,(S a).NoBacktrackingAt j) : K×Bool↪Joined where
  toFun k := Classify (p k.1,order k.1 k.2)
  inj' := by
    rintro ⟨k,s⟩ ⟨j,t⟩ (read : Classify (p k,order k s)=Classify (p j,order j t))
    obtain ⟨a,d,d₁,d₂,atD⟩ := occupied k
    obtain ⟨b,e,e₁,e₂,atE⟩ := occupied j
    rw [←atD,←atE,classify_native_bank_of_edge,classify_native_bank_of_edge] at read
    have eq : a=b := (Sigma.mk.inj_iff.mp (Option.some.inj read)).1
    subst b
    have walls : (S a).wallClass (d.nativeBank (order k s))=(S a).wallClass (e.nativeBank (order j t)) :=
      eq_of_heq (Sigma.mk.inj_iff.mp (Option.some.inj read)).2
    have stays := (retained a d).mpr ⟨k,atD.symm⟩
    have banks : d.nativeBank (order k s)=e.nativeBank (order j t) :=
      unturned_bank_is_unique_wall_bank_in_collar C active ir convex overlap wide (back a i)
        (d.nativeBank (order k s)) (e.nativeBank (order j t)) stays walls
        (bank_follows_own_endpoint C i d d₁ d₂ _) (bank_follows_own_endpoint C i e e₁ e₂ _)
    have physical : d.physicalWall=e.physicalWall :=
      congrArg (fun z : ArtinNativeBank X o a=>Sigma.mk a z.1.val) banks
    have eq : k=j := p.injective (atD.symm.trans (physical.trans atE))
    subst j
    exact Prod.ext rfl ((order k).injective (congrArg Prod.snd banks))

include occupied retained in
theorem horizontal_bank_reads_physical_cut (back : ∀ a j,(S a).NoBacktrackingAt j) (base : sites X o) (k : K×Bool) (x y : C i) :
    let w := horizontalBankEmbedding C active ir convex overlap wide i p order occupied retained back k
    Side base w (.inr ⟨i,x⟩)≠Side base w (.inr ⟨i,y⟩) ↔
      developedArtinSign (p k.1) x.val≠developedArtinSign (p k.1) y.val := by
  obtain ⟨a,d,h₁,h₂,actual⟩ := occupied k.1
  change (Side base (Classify (p k.1,order k.1 k.2)) (.inr ⟨i,x⟩)≠
    Side base (Classify (p k.1,order k.1 k.2)) (.inr ⟨i,y⟩)) ↔ _
  rw [←actual]
  exact artin_outer_horizontal_side_changes_iff C active ir convex overlap wide back base d (order k.1 k.2)
    ((retained a d).mpr ⟨k.1,actual.symm⟩) (bank_follows_own_endpoint C i d h₁ h₂ _) x y

include occupied retained in
theorem changing_outer_wall_in_horizontal_range
    (back : ∀ a j,(S a).NoBacktrackingAt j) (hyp : Rips.FourPoint (metric X o) δ) (base : sites X o) (w : Joined) (x y : C i)
    (changeSide : Side base w (.inr ⟨i,x⟩)≠Side base w (.inr ⟨i,y⟩)) :
    w∈Set.range (horizontalBankEmbedding C active ir convex overlap wide i p order occupied retained back) := by
  obtain ⟨a,d,s,_,_,stays,eq⟩ := changing_outer_wall_has_horizontal_bank
    C active ir convex overlap wide hyp back base w i x y changeSide
  obtain ⟨k,actual⟩ := (retained a d).mp stays
  refine ⟨(k,(order k).symm s),?_⟩
  change Classify (p k,order k ((order k).symm s))=w
  rw [(order k).apply_symm_apply,actual,eq]

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.horizontal_bank_reads_physical_cut
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.changing_outer_wall_in_horizontal_range
