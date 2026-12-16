import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinRobustCollarCuts

/-! A change of joined wall parity at a unit edge is carried by
one actual bank of that edge. A second change along a geodesic
must be carried by a different native bank of the same wall. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Walls WellNestedWordProblem.Geometry.TriangleCore
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts
open scoped Classical
noncomputable section

variable {L V I : Type} {E : L→L→Prop} {X : Local E V} {o : V}
variable [Finite V] {δ M : ℕ} {a : L}

def NativeCrossing (p : Arc (metric X o)) (k : ℕ) (d : DevelopedEdge X o a) : Prop :=
  (d.initial=p.v k ∧ d.terminal=p.v (k+1)) ∨ (d.initial=p.v (k+1) ∧ d.terminal=p.v k)

omit [Finite V] in
theorem native_crossing_hits_bank (p : Arc (metric X o)) {k : ℕ} {d : DevelopedEdge X o a}
    (cross : NativeCrossing p k d) (s : Bool) :
    ∃ m,k ≤ m ∧ m ≤ k+1 ∧ p.v m∈(d.nativeBank s).sites := by
  have h := d.endpoint_on_own_bank s
  rcases cross with ⟨left,right⟩|⟨left,right⟩
  · cases s
    · exact ⟨k+1,by omega,le_rfl,right ▸ h⟩
    · exact ⟨k,le_rfl,by omega,left ▸ h⟩
  · cases s
    · exact ⟨k,le_rfl,by omega,right ▸ h⟩
    · exact ⟨k+1,by omega,le_rfl,left ▸ h⟩

omit [Finite V] in
theorem native_crossing_changes_sign (p : Arc (metric X o)) {k : ℕ} {d : DevelopedEdge X o a}
    (cross : NativeCrossing p k d) :
    developedArtinSign d.physicalWall (p.v k)≠developedArtinSign d.physicalWall (p.v (k+1)) := by
  have flip : d.physicalWall∈physicalSeparators (developedArtinSign (X:=X) (o:=o)) d.initial d.terminal := by
    rw [developed_artin_edge_crosses_its_wall (⟨a,d⟩ : ArtinDevelopedEdge X o)]
    rfl
  change developedArtinSign d.physicalWall d.initial≠developedArtinSign d.physicalWall d.terminal at flip
  rcases cross with ⟨left,right⟩|⟨left,right⟩
  · simpa only [left,right] using flip
  · simpa only [left,right] using flip.symm

variable (C : I→Set (sites X o)) (active : (a : L)→I→Index E a→Prop)
variable (ir : ∀ a,¬ E a a)
variable (convex : ∀ i,Convex (metric X o) (C i))
variable (overlap : ∀ {i j},i≠j → OverlapBound (metric X o) (C i) (C j) (4*δ) M)
variable (wide : WallOriginsSeparate X o (collarTurnThreshold δ (2*δ+1) M+2))
variable (hyp : Rips.FourPoint (metric X o) δ)

local notation "S" => (fun a=>selectedArtinCollarWallGeometry (ir a) δ M C (active a) convex overlap wide)
local notation "Classify" => (classifyNativeBank (fun a=>BankTurnGeometry.wallSetoid (S a)))
local notation "Sign" => (developedBankSign (X:=X) (o:=o))

include hyp in
theorem joined_parity_change_on_native_crossing
    (p : Arc (metric X o)) {k : ℕ} {d : DevelopedEdge X o a} (cross : NativeCrossing p k d)
    (c : ArtinBankWallType (fun a=>(S a).wallSetoid)) :
    classParity Classify Sign c (p.v k) (p.v (k+1))≠0 ↔
      ∃ s : Bool,Classify (d.physicalWall,s)=c := by
  have read : classParity Classify Sign c d.initial d.terminal=
      if Classify (d.physicalWall,true)=c ∨ Classify (d.physicalWall,false)=c then 1 else 0 :=
    developed_wall_class_parity_at_edge C active ir convex overlap wide hyp d c
  have link : classParity Classify Sign c (p.v k) (p.v (k+1))=
      classParity Classify Sign c d.initial d.terminal := by
    rcases cross with ⟨left,right⟩|⟨left,right⟩
    · rw [left,right]
    · rw [left,right,class_parity_comm Classify Sign c]
  rw [link,read]
  by_cases h : Classify (d.physicalWall,true)=c ∨ Classify (d.physicalWall,false)=c
  · rw [ite_eq_left h]
    exact ⟨fun _=>h.elim (fun h=>⟨true,h⟩) (fun h=>⟨false,h⟩),fun _=>by decide⟩
  · rw [ite_eq_right h]
    refine ⟨fun impossible=>(impossible rfl).elim,?_⟩
    rintro ⟨s,read⟩
    cases s
    · exact (h (.inr read)).elim
    · exact (h (.inl read)).elim

include hyp in
theorem another_joined_crossing_uses_distinct_bank
    (p : Arc (metric X o)) {k j : ℕ} (jk : j≠k) (valid : j < p.n)
    {d : DevelopedEdge X o a} (s : Bool)
    (unique : ∀ i < p.n,developedArtinSign d.physicalWall (p.v i)≠
      developedArtinSign d.physicalWall (p.v (i+1)) → i=k)
    (change_ : classParity Classify Sign (Classify (d.physicalWall,s)) (p.v j) (p.v (j+1))≠0) :
    ∃ (e : DevelopedEdge X o a) (t : Bool) (z : ℕ),
      NativeCrossing p j e ∧ j ≤ z ∧ z ≤ j+1 ∧ p.v z∈(e.nativeBank t).sites ∧
      (S a).SameWall (d.nativeBank s) (e.nativeBank t) ∧ d.nativeBank s≠e.nativeBank t := by
  have unit : (metric X o).d (p.v j) (p.v (j+1))=1 := by
    rw [p.iso j (j+1) (by omega) (by omega)]
    omega
  obtain ⟨b,e,points⟩ := developed_metric_unit_is_native_edge unit
  obtain ⟨t,equals⟩ := (joined_parity_change_on_native_crossing C active ir convex overlap wide hyp
    p points (Classify (d.physicalWall,s))).mp change_
  rw [classify_native_bank_of_edge,classify_native_bank_of_edge] at equals
  have same : b=a := (Sigma.mk.inj_iff.mp (Option.some.inj equals)).1
  subst b
  have connected : (S a).wallClass (d.nativeBank s)=(S a).wallClass (e.nativeBank t) :=
    (eq_of_heq (Sigma.mk.inj_iff.mp (Option.some.inj equals)).2).symm
  obtain ⟨z,lo,hi,atZ⟩ := native_crossing_hits_bank p points t
  refine ⟨e,t,z,points,lo,hi,atZ,(S a).wall_class_eq_iff.mp connected,?_⟩
  intro equal
  have read : d.physicalWall=e.physicalWall := congrArg (Sigma.mk a)
    (congrArg (fun b : ArtinNativeBank X o a=>b.1.val) equal)
  have hit := native_crossing_changes_sign p points
  rw [←read] at hit
  exact jk (unique j valid hit)

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.another_joined_crossing_uses_distinct_bank
