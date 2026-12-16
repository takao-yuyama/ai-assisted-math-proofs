import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinSelectedCollarTurns
import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotWallUnitSteps

/-! The parity of crossings of a joined wall restricts to the
membership difference of its turn chamber. The corrected sign is
therefore constant on the outer side of that collar. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Walls WellNestedWordProblem.Geometry.TriangleCore
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge
open Relation
open scoped Classical
noncomputable section

variable {L V I : Type} {E : L→L→Prop} {X : Local E V} {o : V}
variable [Finite V] {δ M : ℕ}

theorem developed_metric_unit_is_native_edge {x y : sites X o} (one : (metric X o).d x y=1) :
    ∃ (a : L) (d : DevelopedEdge X o a),
      (d.initial=x ∧ d.terminal=y) ∨ (d.initial=y ∧ d.terminal=x) := by
  obtain ⟨w,read,_,length⟩ := geodesic_word E x.val y.val
  have unit : w.length=1 := length.trans one
  obtain ⟨p,rfl⟩ := List.length_eq_one_iff.mp unit
  obtain ⟨a,s⟩ := p
  have value : letter E (a,s)=x.val⁻¹*y.val := by
    simpa only [cons_eval,nil_eval,mul_one] using read
  cases s
  · change (gen E a)⁻¹=x.val⁻¹*y.val at value
    have prev : gen E a=y.val⁻¹*x.val := by
      simpa only [inv_inv,mul_inv_rev] using congrArg Inv.inv value
    have endpoint : x.val=y.val*gen E a := by rw [prev,mul_inv_cancel_left]
    have path := (reaches X o y).reverse.append (reaches X o x)
    rw [←prev] at path
    exact ⟨a,⟨y,x,endpoint,positive_edge_of_path X a path⟩,.inr ⟨rfl,rfl⟩⟩
  · change gen E a=x.val⁻¹*y.val at value
    have endpoint : y.val=x.val*gen E a := by rw [value,mul_inv_cancel_left]
    have path := (reaches X o x).reverse.append (reaches X o y)
    rw [←value] at path
    exact ⟨a,⟨x,y,endpoint,positive_edge_of_path X a path⟩,.inl ⟨rfl,rfl⟩⟩

omit [Finite V] in
theorem convex_artin_collar_unit_path {C : Set (sites X o)} (convex : Convex (metric X o) C)
    {x y : sites X o} (hx : x∈C) (hy : y∈C) :
    ReflTransGen (fun u v=>u∈C ∧ v∈C ∧ (metric X o).d u v=1) x y := by
  obtain ⟨p,first,last,length⟩ := geodesic X o x y
  have inside (i : ℕ) (small : i≤p.n) : p.v i∈C := by
    have left := p.iso 0 i (Nat.zero_le _) small
    have right := p.iso i p.n small le_rfl
    change (metric X o).d p.first (p.v i)=_ at left
    change (metric X o).d (p.v i) p.last=_ at right
    rw [first] at left
    rw [last] at right
    apply convex x hx y hy
    omega
  have route (i : ℕ) (small : i≤p.n) :
      ReflTransGen (fun u v=>u∈C ∧ v∈C ∧ (metric X o).d u v=1) x (p.v i) := by
    induction i with
    | zero => rw [show p.v 0=x from first]
    | succ i ih =>
      refine (ih (by omega)).tail ⟨inside i (by omega),inside (i+1) small,?_⟩
      rw [p.iso i (i+1) (by omega) small]
      omega
  exact last ▸ route p.n le_rfl

variable (C : I→Set (sites X o)) (active : (a : L)→I→Index E a→Prop)
variable (ir : ∀ a,¬ E a a)
variable (convex : ∀ i,Convex (metric X o) (C i))
variable (overlap : ∀ {i j},i≠j → OverlapBound (metric X o) (C i) (C j) (4*δ) M)
variable (wide : WallOriginsSeparate X o (collarTurnThreshold δ (2*δ+1) M+2))

local notation "S" => (fun a=>selectedArtinCollarWallGeometry (ir a) δ M C (active a) convex overlap wide)
local notation "Classify" => (classifyNativeBank (fun a=>BankTurnGeometry.wallSetoid (S a)))
local notation "Sign" => (developedBankSign (X:=X) (o:=o))

theorem developed_wall_class_parity_at_edge (hyp : Rips.FourPoint (metric X o) δ)
    {a : L} (u : DevelopedEdge X o a) (c : ArtinBankWallType (fun a=>(S a).wallSetoid)) :
    classParity Classify Sign c u.initial u.terminal=
      if Classify (u.physicalWall,true)=c ∨ Classify (u.physicalWall,false)=c then 1 else 0 := by
  have different : Classify (u.physicalWall,true)≠Classify (u.physicalWall,false) := by
    intro eq
    rw [classify_native_bank_of_edge,classify_native_bank_of_edge] at eq
    exact developed_edge_bank_classes_distinct (S a) rfl hyp u
      (eq_of_heq (Sigma.mk.inj_iff.mp (Option.some.inj eq)).2)
  have read := class_parity_at_two_distinct_banks Classify Sign c different (developed_banks_separate_edge u)
  by_cases yes : Classify (u.physicalWall,true)=c ∨ Classify (u.physicalWall,false)=c
  · simpa only [ite_eq_left yes] using read
  · simpa only [ite_eq_right yes] using read

theorem native_banks_in_joined_turn_iff_boundary
    {a b : L} {i : I} (d : DevelopedEdge X o a) (u : DevelopedEdge X o b)
    {r : sites X o} (root : r∈C i) (inside : u.initial∈C i) (outside : u.terminal∈C i)
    (localBack : (S a).NoBacktrackingAt i) (p : ArtinNativeBank X o a)
    (holding : (S a).attach p (selectedTurnOf C (active a) i d r root)) :
    let U := turnChamber (C i) (selectedTurnCuts (active a i) d) r
    let c : ArtinBankWallType (fun a=>(S a).wallSetoid) := some ⟨a,(S a).wallClass p⟩
    (Classify (u.physicalWall,true)=c ∨ Classify (u.physicalWall,false)=c) ↔
      ¬(u.initial∈U ↔ u.terminal∈U) := by
  let U := turnChamber (C i) (selectedTurnCuts (active a i) d) r
  change (_ ∨ _) ↔ ¬ (u.initial∈U ↔ u.terminal∈U)
  simp only [classify_native_bank_of_edge,Option.some.injEq,Sigma.mk.inj_iff]
  rw [selected_chamber_membership_changes_iff _ u inside outside]
  by_cases directions : b=a
  · subst b
    let t := selectedTurnOf C (active a) i d r root
    have link (s : Bool) :
        (S a).wallClass (u.nativeBank s)=(S a).wallClass p ↔
        (QuotientGroup.mk u.initial.val : Index E a)∈selectedTurnCuts (active a i) d ∧ u.bankEndpoint s∈U := by
      have near : u.bankEndpoint s∈C i := by cases s <;> assumption
      have equivalent := native_bank_attaches_iff_endpoint (ir a) C (active a) i d u r root s near
      refine ⟨fun linked=>equivalent.mp ?_,fun cut=>(S a).wall_class_of_common_turn (equivalent.mpr cut) holding⟩
      exact (S a).attaches_of_same_wall_at_collar (t:=t) localBack holding linked.symm
        ⟨u.bankEndpoint s,u.endpoint_on_own_bank s,near⟩
    have raw : (∃ q∈selectedTurnCuts (active a i) d,(⟨a,q⟩ : PhysicalWall E)=u.physicalWall) ↔
        (QuotientGroup.mk u.initial.val : Index E a)∈selectedTurnCuts (active a i) d := by
      constructor
      · rintro ⟨q,mark,eq⟩
        have same : q=(QuotientGroup.mk u.initial.val : Index E a) := eq_of_heq (Sigma.mk.inj_iff.mp eq).2
        exact same ▸ mark
      · exact fun h=>⟨_,h,rfl⟩
    simp only [heq_eq_eq,true_and,raw]
    change ((S a).wallClass (u.nativeBank true)=(S a).wallClass p ∨
      (S a).wallClass (u.nativeBank false)=(S a).wallClass p) ↔
      _ ∧ (u.initial∈U ∨ u.terminal∈U)
    rw [link true,link false]
    change (_ ∧ u.initial∈U) ∨ (_ ∧ u.terminal∈U) ↔ _ ∧ (u.initial∈U ∨ u.terminal∈U)
    tauto
  · constructor
    · rintro (⟨e,_⟩|⟨e,_⟩) <;> exact (directions e).elim
    · rintro ⟨⟨q,_,eq⟩,_⟩
      exact (directions ((Sigma.mk.inj_iff.mp eq).1.symm)).elim

theorem artin_joined_wall_parity_on_collar
    (hyp : Rips.FourPoint (metric X o) δ) {a : L} {i : I} (d : DevelopedEdge X o a)
    {r : sites X o} (root : r∈C i) (localBack : (S a).NoBacktrackingAt i)
    (p : ArtinNativeBank X o a) (holding : (S a).attach p (selectedTurnOf C (active a) i d r root))
    {x y : sites X o} (hx : x∈C i) (hy : y∈C i) :
    let U := turnChamber (C i) (selectedTurnCuts (active a i) d) r
    let c : ArtinBankWallType (fun a=>(S a).wallSetoid) := some ⟨a,(S a).wallClass p⟩
    classParity Classify Sign c x y=chamberFlag U x-chamberFlag U y := by
  let U := turnChamber (C i) (selectedTurnCuts (active a i) d) r
  let c : ArtinBankWallType (fun a=>(S a).wallSetoid) := some ⟨a,(S a).wallClass p⟩
  have forward {b : L} (w : DevelopedEdge X o b) (left : w.initial∈C i) (right : w.terminal∈C i) :
      classParity Classify Sign c w.initial w.terminal=
        if w.initial∈U ↔ w.terminal∈U then 0 else 1 := by
    rw [developed_wall_class_parity_at_edge C active ir convex overlap wide hyp w c]
    have iff_ : (Classify (w.physicalWall,true)=c ∨ Classify (w.physicalWall,false)=c) ↔
        ¬ (w.initial∈U ↔ w.terminal∈U) :=
      native_banks_in_joined_turn_iff_boundary C active ir convex overlap wide d w root
        left right localBack p holding
    by_cases same : w.initial∈U ↔ w.terminal∈U
    · rw [ite_eq_left same,ite_eq_right (fun h=>iff_.mp h same)]
    · rw [ite_eq_right same,ite_eq_left (iff_.mpr same)]
  apply class_parity_of_chamber_edges Classify Sign developed_bank_separators_finite c U
    (fun u v=>u∈C i ∧ v∈C i ∧ (metric X o).d u v=1) _
    (convex_artin_collar_unit_path (convex i) hx hy)
  intro u v edge
  obtain ⟨b,w,⟨initial,terminal⟩|⟨initial,terminal⟩⟩ := developed_metric_unit_is_native_edge edge.2.2
  · subst u v
    exact forward w edge.1 edge.2.1
  · subst u v
    rw [class_parity_comm Classify Sign c,forward w edge.2.1 edge.1]
    by_cases same : w.initial∈U ↔ w.terminal∈U
    · rw [ite_eq_left same,ite_eq_left same.symm]
    · rw [ite_eq_right same,ite_eq_right (fun h=>same h.symm)]

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.artin_joined_wall_parity_on_collar
