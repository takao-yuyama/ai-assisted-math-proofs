import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinOuterCollarWallSides

/-! Every wall which has nonconstant outer trace on a collar
is carried there by an unturned native bank. Hence unmatched
wall classes are constant on that outer boundary. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Walls WellNestedWordProblem.Geometry.TriangleCore
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts
open Relation
open scoped Classical
noncomputable section

variable {L V I : Type} {E : L→L→Prop} {X : Local E V} {o : V}
variable [Finite V] {δ M : ℕ}
variable (C : I→Set (sites X o)) (active : (a : L)→I→Index E a→Prop)
variable (ir : ∀ a,¬E a a)
variable (convex : ∀ i,Convex (metric X o) (C i))
variable (overlap : ∀ {i j},i≠j → OverlapBound (metric X o) (C i) (C j) (4*δ) M)
variable (wide : WallOriginsSeparate X o (collarTurnThreshold δ (2*δ+1) M+2))

local notation "S" => (fun a=>selectedArtinCollarWallGeometry (ir a) δ M C (active a) convex overlap wide)
local notation "Classify" => (classifyNativeBank (fun a=>BankTurnGeometry.wallSetoid (S a)))
local notation "Joined" => (ArtinBankWallType (fun a=>BankTurnGeometry.wallSetoid (S a)))
local notation "Sign" => (developedBankSign (X:=X) (o:=o))
local notation "Side" => (artinOuterWallSide C active ir convex overlap wide)

private theorem changes_on_unit_route {A : Set (sites X o)}
    (cv : Convex (metric X o) A) (sign : sites X o→Bool)
    {x y : sites X o} (hx : x∈A) (hy : y∈A) (diff : sign x≠sign y) :
    ∃ (a : L) (d : DevelopedEdge X o a),
      d.initial∈A ∧ d.terminal∈A ∧ sign d.initial≠sign d.terminal := by
  have p := convex_artin_collar_unit_path cv hx hy
  induction p with
  | refl => exact (diff rfl).elim
  | @tail v z _ step ih =>
    by_cases same : sign v=sign z
    · exact ih step.1 (fun h=>diff (h.trans same))
    · obtain ⟨a,d,⟨l,r⟩|⟨l,r⟩⟩ := developed_metric_unit_is_native_edge step.2.2
      · exact ⟨a,d,l.symm ▸ step.1,r.symm ▸ step.2.1,l.symm ▸ r.symm ▸ same⟩
      · exact ⟨a,d,l.symm ▸ step.2.1,r.symm ▸ step.1,l.symm ▸ r.symm ▸ Ne.symm same⟩

theorem outer_wall_constant_of_turn
    (hyp : Rips.FourPoint (metric X o) δ) (back : ∀ a i,(S a).NoBacktrackingAt i)
    (base : sites X o) (c : Joined) (i : I) (t : AllSelectedArtinTurns C active)
    (atTurn : WallTurnAt C active ir convex overlap wide c i t) (x y : C i) :
    Side base c (.inr ⟨i,x⟩)=Side base c (.inr ⟨i,y⟩) := by
  obtain ⟨a,j,t⟩ := t
  obtain ⟨eq,p,attached,read⟩ := atTurn
  change j=i at eq
  subst j
  obtain ⟨d,label,r,inside,shape⟩ := t.property
  let T := selectedTurnOf C (active a) i d r inside
  have same : (⟨i,t⟩ : SelectedArtinTurns X o a C (active a))=T := by
    unfold T selectedTurnOf
    exact congrArg (Sigma.mk i) (Subtype.ext (Prod.ext label.symm shape))
  change (S a).attach p (⟨i,t⟩ : SelectedArtinTurns X o a C (active a)) at attached
  rw [same] at attached
  rw [read]
  exact artin_outer_turn_side_constant C active ir convex overlap wide hyp back base d inside p attached x y

set_option maxHeartbeats 800000 in
theorem changing_outer_wall_has_horizontal_bank
    (hyp : Rips.FourPoint (metric X o) δ) (back : ∀ a i,(S a).NoBacktrackingAt i)
    (base : sites X o) (c : Joined) (i : I) (x y : C i)
    (different : Side base c (.inr ⟨i,x⟩)≠Side base c (.inr ⟨i,y⟩)) :
    ∃ (a : L) (d : DevelopedEdge X o a) (s : Bool),
      d.initial∈C i ∧ d.terminal∈C i ∧
      ¬active a i (QuotientGroup.mk d.initial.val) ∧ Classify (d.physicalWall,s)=c := by
  have noTurn : ¬∃ t,WallTurnAt C active ir convex overlap wide c i t :=
    fun ⟨t,h⟩=>different (outer_wall_constant_of_turn C active ir convex overlap wide hyp back base c i t h x y)
  have empty : selectedTurnSetForWall C active ir convex overlap wide c i=∅ := by
    unfold selectedTurnSetForWall
    exact dite_eq_right noTurn
  have compare (u : C i) : Side base c (.inr ⟨i,u⟩)=joinedArtinSide Classify base c u.val := by
    unfold artinOuterWallSide correctedWallSide joinedArtinSide
    rw [corrected_wall_parity_of_unturned_collar _ _ c i u empty]
  rw [compare,compare] at different
  have changed := (joined_artin_side_diff_iff Classify base c x.val y.val).mp different
  obtain ⟨b,crossed,read⟩ := parity_changed_class_support Classify Sign x.val y.val changed
  obtain ⟨a,d,first,last,hit⟩ := changes_on_unit_route (convex i) (Sign b) x.property y.property crossed
  change b∈physicalSeparators Sign d.initial d.terminal at hit
  rw [developed_banks_separate_edge] at hit
  have item : ∃ (s : Bool),b=(d.physicalWall,s) := by
    rcases Set.mem_insert_iff.mp hit with eq|other
    · exact ⟨true,eq⟩
    · exact ⟨false,Set.mem_singleton_iff.mp other⟩
  obtain ⟨s,rfl⟩ := item
  refine ⟨a,d,s,first,last,?_,read⟩
  intro turned
  let r := d.bankEndpoint s
  have here : r∈C i := by
    cases s
    · exact last
    · exact first
  let T := selectedTurnOf C (active a) i d r here
  have atNative : (S a).attach (d.nativeBank s) T := by
    apply (native_bank_attaches_iff_endpoint (ir a) C (active a) i d d r here s here).mpr
    refine ⟨⟨⟨d,rfl,rfl⟩,turned⟩,here,?_⟩
    exact fun _ _=>rfl
  have classRead := classify_native_bank_of_edge (fun z=>(S z).wallSetoid) d s
  exact noTurn ⟨⟨a,T⟩,rfl,d.nativeBank s,atNative,read.symm.trans classRead⟩

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.changing_outer_wall_has_horizontal_bank
