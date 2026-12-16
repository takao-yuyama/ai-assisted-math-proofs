import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinTurnAttachments
import WellNestedWordProblem.MalnormalSpecialQuotients.CollarWallGeometry
import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinConvexLocal

/-! The convex Artin collar chambers and the two physical banks
of every occupied wall supply the hypotheses of the wall-route
construction. One can designate which banks turn in each collar. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open WellNestedWordProblem.Geometry WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot WellNestedWordProblem.MalnormalSpecialQuotients.Development
open WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts
noncomputable section

variable {L V I : Type} {E : L→L→Prop} {a : L} {X : Local E V} {o : V}

abbrev ArtinNativeBank (X : Local E V) (o : V) (a : L) :=
  {c : Index E a // ∃ d : DevelopedEdge X o a,(QuotientGroup.mk d.initial.val : Index E a)=c}×Bool

def ArtinNativeBank.representative (b : ArtinNativeBank X o a) : DevelopedEdge X o a :=
  b.1.property.choose

theorem ArtinNativeBank.representative_coset (b : ArtinNativeBank X o a) :
    (QuotientGroup.mk b.representative.initial.val : Index E a)=b.1.val :=
  b.1.property.choose_spec

def ArtinNativeBank.sites (b : ArtinNativeBank X o a) : Set (sites X o) :=
  b.representative.turnBank b.2

abbrev ArtinTurnPiecesOn (X : Local E V) (o : V) (a : L) (C : I→Set (sites X o))
    (cuts : I→DevelopedEdge X o a→Set (Index E a)) :=
  Σ i : I,{p : Hyperplane X×Set (sites X o) // ∃ d : DevelopedEdge X o a,
    wall X a d.projects=p.1 ∧ ∃ r∈C i,p.2=turnChamber (C i) (cuts i d) r}

abbrev ArtinTurnPieces (X : Local E V) (o : V) (a : L) (C : I→Set (sites X o)) :=
  ArtinTurnPiecesOn X o a C (fun _=>turnCuts)

def artinBankAttachesOn (C : I→Set (sites X o)) (cuts : I→DevelopedEdge X o a→Set (Index E a))
    (turnsHere : I→Index E a→Prop) (b : ArtinNativeBank X o a) (t : ArtinTurnPiecesOn X o a C cuts) : Prop :=
  turnsHere t.1 b.1.val ∧ wall X a b.representative.projects=t.2.val.1 ∧
    (b.sites∩t.2.val.2).Nonempty

def artinBankAttaches (C : I→Set (sites X o)) (turnsHere : I→Index E a→Prop)
    (b : ArtinNativeBank X o a) (t : ArtinTurnPieces X o a C) : Prop :=
  artinBankAttachesOn C (fun _=>turnCuts) turnsHere b t

theorem turn_cuts_depend_only_on_label (u v : DevelopedEdge X o a)
    (same : wall X a u.projects=wall X a v.projects) : turnCuts u=turnCuts v := by
  ext c
  simp only [turnCuts,Set.mem_ofPred_eq,same]

theorem artin_bank_turn_unique_on (ir : ¬ E a a) (C : I→Set (sites X o))
    (cuts : I→DevelopedEdge X o a→Set (Index E a))
    (sameCuts : ∀ i u v,wall X a u.projects=wall X a v.projects → cuts i u=cuts i v)
    (turnsHere : I→Index E a→Prop)
    {b : ArtinNativeBank X o a} {t s : ArtinTurnPiecesOn X o a C cuts}
    (left : artinBankAttachesOn C cuts turnsHere b t) (right : artinBankAttachesOn C cuts turnsHere b s)
    (same : t.1=s.1) : t=s := by
  obtain ⟨i,T⟩ := t
  obtain ⟨j,S⟩ := s
  change i=j at same
  subst j
  obtain ⟨d,labelD,r,hr,onLeft⟩ := T.property
  obtain ⟨e,labelE,q,hq,onRight⟩ := S.property
  have l : wall X a b.representative.projects=wall X a d.projects := left.2.1.trans labelD.symm
  have r_ : wall X a b.representative.projects=wall X a e.projects := right.2.1.trans labelE.symm
  obtain ⟨Z,_,unique⟩ := oriented_bank_attaches_to_unique_cut_chamber ir b.representative (C i)
    (cuts i b.representative) b.2 (by
      obtain ⟨z,bank,turn⟩ := left.2.2
      rw [onLeft] at turn
      exact ⟨z,turn.1,bank⟩)
  have leftAt : T.val.2=Z :=
    unique T.val.2 ⟨⟨r,hr,onLeft.trans (congrArg (fun K=>turnChamber (C i) K r) (sameCuts _ _ _ l)).symm⟩,
      Set.inter_comm b.sites T.val.2 ▸ left.2.2⟩
  have rightAt : S.val.2=Z :=
    unique S.val.2 ⟨⟨q,hq,onRight.trans (congrArg (fun K=>turnChamber (C i) K q) (sameCuts _ _ _ r_)).symm⟩,
      Set.inter_comm b.sites S.val.2 ▸ right.2.2⟩
  have labels : T.val.1=S.val.1 := left.2.1.symm.trans right.2.1
  exact congrArg (Sigma.mk i) (Subtype.ext (Prod.ext labels (leftAt.trans rightAt.symm)))

theorem artin_bank_turn_unique (ir : ¬ E a a) (C : I→Set (sites X o)) (turnsHere : I→Index E a→Prop)
    {b : ArtinNativeBank X o a} {t s : ArtinTurnPieces X o a C}
    (left : artinBankAttaches C turnsHere b t) (right : artinBankAttaches C turnsHere b s)
    (same : t.1=s.1) : t=s :=
  artin_bank_turn_unique_on ir C (fun _=>turnCuts) (fun _=>turn_cuts_depend_only_on_label) turnsHere left right same

variable [Finite V]

theorem artin_selected_bank_distances_of_wide_origins (ir : ¬ E a a) (radius : ℕ)
    (C : I→Set (sites X o))
    (cuts : I→DevelopedEdge X o a→Set (Index E a))
    (turnsHere : I→Index E a→Prop)
    (readCut : ∀ i (u d : DevelopedEdge X o a),wall X a u.projects=wall X a d.projects →
      turnsHere i (QuotientGroup.mk u.initial.val) → (QuotientGroup.mk u.initial.val : Index E a)∈cuts i d)
    (wide : WallOriginsSeparate X o (radius+2))
    {u v : ArtinNativeBank X o a} {t : ArtinTurnPiecesOn X o a C cuts} (distinct : u≠v)
    (au : artinBankAttachesOn C cuts turnsHere u t) (av : artinBankAttachesOn C cuts turnsHere v t)
    (x : sites X o) (hx : x∈u.sites∩t.2.val.2) (y : sites X o) (hy : y∈t.2.val.2∩v.sites) :
    radius≤(metric X o).d x y := by
  obtain ⟨d,read,r,_,same⟩ := t.2.property
  have different : (u.representative.physicalWall,u.2)≠(v.representative.physicalWall,v.2) := by
    intro eq
    apply distinct
    have classes : (QuotientGroup.mk u.representative.initial.val : Index E a)=
        QuotientGroup.mk v.representative.initial.val :=
      eq_of_heq (Sigma.mk.inj_iff.mp (congrArg Prod.fst eq)).2
    rw [u.representative_coset,v.representative_coset] at classes
    have signs : u.2=v.2 := congrArg (fun p : PhysicalWall E×Bool=>p.2) eq
    exact Prod.ext (Subtype.ext classes) signs
  rw [same] at hx hy
  have marked := readCut t.1 u.representative d (au.2.1.trans read.symm)
    (u.representative_coset.symm ▸ au.1)
  by_contra! near
  exact different (short_turn_path_returns_to_same_bank ir _ wide u.representative v.representative
    (au.2.1.trans av.2.1.symm) marked hx.1 hy.2 hx.2 hy.1 near.le)

def artinCollarWallGeometryOn (ir : ¬ E a a) (δ M : ℕ) (C : I→Set (sites X o))
    (cuts : I→DevelopedEdge X o a→Set (Index E a))
    (sameCuts : ∀ i u v,wall X a u.projects=wall X a v.projects → cuts i u=cuts i v)
    (turnsHere : I→Index E a→Prop)
    (readCut : ∀ i (u d : DevelopedEdge X o a),wall X a u.projects=wall X a d.projects →
      turnsHere i (QuotientGroup.mk u.initial.val) → (QuotientGroup.mk u.initial.val : Index E a)∈cuts i d)
    (convex : ∀ i,Convex (metric X o) (C i))
    (overlap : ∀ {i j},i≠j → OverlapBound (metric X o) (C i) (C j) (4*δ) M)
    (wide : WallOriginsSeparate X o (collarTurnThreshold δ (2*δ+1) M+2)) :
    BankTurnGeometry (metric X o) (ArtinNativeBank X o a) (ArtinTurnPiecesOn X o a C cuts) I δ M where
  bank := ArtinNativeBank.sites
  turn t := t.2.val.2
  collar t := t.1
  baseCollar := C
  attach := artinBankAttachesOn C cuts turnsHere
  bankConvex b := b.representative.turn_bank_convex b.2
  turnConvex t := by
    obtain ⟨d,_,r,_,same⟩ := t.2.property
    rw [same]
    exact turn_chamber_convex ir (convex t.1) _ _
  bankGated b := by
    apply convex_sites_gated X o _ _ (b.representative.turn_bank_convex b.2)
    exact ⟨if b.2 then b.representative.initial else b.representative.terminal,by cases h : b.2 <;> rfl⟩
  turnGated t := by
    obtain ⟨d,_,r,hr,same⟩ := t.2.property
    rw [same]
    exact convex_sites_gated X o _ ⟨r,⟨hr,fun _ _=>rfl⟩⟩ (turn_chamber_convex ir (convex t.1) _ _)
  interface across := across.2.2
  unique x y eq := artin_bank_turn_unique_on ir C cuts sameCuts turnsHere x y eq
  inside t x hx := by
    obtain ⟨d,_,r,_,same⟩ := t.2.property
    rw [same] at hx
    exact hx.1
  overlap := overlap
  separation := artin_selected_bank_distances_of_wide_origins ir _ C cuts turnsHere readCut wide

def artinCollarWallGeometry (ir : ¬ E a a) (δ M : ℕ)
    (C : I→Set (sites X o)) (turnsHere : I→Index E a→Prop)
    (convex : ∀ i,Convex (metric X o) (C i))
    (overlap : ∀ {i j},i≠j → OverlapBound (metric X o) (C i) (C j) (4*δ) M)
    (wide : WallOriginsSeparate X o (collarTurnThreshold δ (2*δ+1) M+2)) :
    BankTurnGeometry (metric X o) (ArtinNativeBank X o a) (ArtinTurnPieces X o a C) I δ M :=
  artinCollarWallGeometryOn ir δ M C (fun _=>turnCuts) (fun _=>turn_cuts_depend_only_on_label) turnsHere
    (fun _ u _ eq _=>⟨u,eq,rfl⟩) convex overlap wide


end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.artinCollarWallGeometry
