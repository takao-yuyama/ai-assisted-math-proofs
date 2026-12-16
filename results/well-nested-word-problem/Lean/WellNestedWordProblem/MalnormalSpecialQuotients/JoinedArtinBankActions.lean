import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinTurnBankTransport
import WellNestedWordProblem.MalnormalSpecialQuotients.JoinedCollarWallEquivariance

/-! Translation of each bank-turn-bank step gives the action
on joined walls. Occupied bank parity then transforms by the
usual basepoint correction. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Walls WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.MalnormalSpecialQuotients.Development
open WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge WellNestedWordProblem.MalnormalSpecialQuotients.Superconvex
open scoped Pointwise
noncomputable section

variable {G L V I : Type} [Group G] {E : L→L→Prop} {X : Local E V} {o : V}
variable [Finite V] [Fintype L] [MulAction G (sites X o)] [MulAction G I]
variable {δ M : ℕ}
variable (C : I→Set (sites X o)) (active : (a : L)→I→Index E a→Prop)
variable (ir : ∀ a,¬E a a)
variable (convex : ∀ i,Convex (metric X o) (C i))
variable (overlap : ∀ {i j},i≠j → OverlapBound (metric X o) (C i) (C j) (4*δ) M)
variable (wide : WallOriginsSeparate X o (collarTurnThreshold δ (2*δ+1) M+2))
variable (iso : ∀ (g : G) (x y : sites X o),(metric X o).d (g • x) (g • y)=(metric X o).d x y)

local notation "BAct" => (occupiedArtinBankAction ir iso)
local notation "BMove" => (moveOccupiedArtinBank ir iso)
local notation "S" => (fun a=>selectedArtinCollarWallGeometry (ir a) δ M C (active a) convex overlap wide)
local notation "Joined" => (ArtinBankWallType (fun a=>BankTurnGeometry.wallSetoid (S a)))
local notation "Classify" => (classifyNativeBank (fun a=>BankTurnGeometry.wallSetoid (S a)))

variable (collars : ∀ (g : G) i (x : sites X o),g • x∈C (g • i) ↔ x∈C i)
variable (labels : ∀ (g : G) (b c : OccupiedArtinBank X o),
  occupiedBankLabel (moveOccupiedArtinBank (X:=X) (o:=o) ir iso g b)=occupiedBankLabel (moveOccupiedArtinBank (X:=X) (o:=o) ir iso g c) ↔ occupiedBankLabel b=occupiedBankLabel c)
variable (chosen : ∀ (g : G) i (b : OccupiedArtinBank X o),
  occupiedBankActive active (g • i) (moveOccupiedArtinBank (X:=X) (o:=o) ir iso g b) ↔ occupiedBankActive active i b)

def occupiedJoinedClass (b : OccupiedArtinBank X o) : Joined :=
  some ⟨b.1,(S b.1).wallClass b.2⟩

theorem attachment_recognized {a : L}
    (b : ArtinNativeBank X o a) (t : SelectedArtinTurns X o a C (active a)) :
    occupiedBankAttaches C active (⟨a,b⟩ : OccupiedArtinBank X o) ⟨a,t⟩ ↔ (S a).attach b t := by
  change (_ ∧ (_,_) = (_,_) ∧ _) ↔ (_ ∧ _ ∧ _)
  rw [Prod.mk.injEq]
  tauto

private theorem attached_banks_have_joined_class
    {b c : OccupiedArtinBank X o} {t : AllSelectedArtinTurns C active}
    (hb : occupiedBankAttaches C active b t) (hc : occupiedBankAttaches C active c t) :
    occupiedJoinedClass C active ir convex overlap wide b=occupiedJoinedClass C active ir convex overlap wide c := by
  obtain ⟨a,b⟩ := b
  obtain ⟨e,c⟩ := c
  obtain ⟨f,t⟩ := t
  have ea : a=f := congrArg Prod.fst hb.2.1
  have ee : e=f := congrArg Prod.fst hc.2.1
  subst a
  subst e
  have bT := (attachment_recognized C active ir convex overlap wide b t).mp hb
  have cT := (attachment_recognized C active ir convex overlap wide c t).mp hc
  exact congrArg (fun w : (S f).Wall=>(some ⟨f,w⟩ : Joined)) ((S f).wall_class_of_common_turn bT cT)

include collars labels chosen in
theorem translation_preserves_joined_class
    (g : G) {b c : OccupiedArtinBank X o}
    (h : occupiedJoinedClass C active ir convex overlap wide b=occupiedJoinedClass C active ir convex overlap wide c) :
    occupiedJoinedClass C active ir convex overlap wide (BMove g b)=
      occupiedJoinedClass C active ir convex overlap wide (BMove g c) := by
  obtain ⟨a,b⟩ := b
  obtain ⟨bLabel,c⟩ := c
  have eq : a=bLabel := (Sigma.mk.inj_iff.mp (Option.some.inj h)).1
  subst bLabel
  have same : (S a).SameWall b c :=
    (S a).wall_class_eq_iff.mp (eq_of_heq (Sigma.mk.inj_iff.mp (Option.some.inj h)).2)
  clear h
  induction same with
  | refl => rfl
  | @tail y z _ step ih =>
    obtain ⟨t,hy,hz⟩ := step
    obtain ⟨t',_,hY,hZ,_⟩ := common_attachment_translates ir iso C active collars labels chosen
      g ⟨a,y⟩ ⟨a,z⟩ ⟨a,t⟩
      ((attachment_recognized C active ir convex overlap wide y t).mpr hy)
      ((attachment_recognized C active ir convex overlap wide z t).mpr hz)
    exact ih.trans (attached_banks_have_joined_class C active ir convex overlap wide hY hZ)

private def withEmptyBankAction : MulAction G (Option (OccupiedArtinBank X o)) where
  smul g := Option.map (BMove g)
  one_smul b := by
    letI := BAct
    cases b with
    | none => rfl
    | some b => exact congrArg some (one_smul G b)
  mul_smul g h b := by
    letI := BAct
    cases b with
    | none => rfl
    | some b => exact congrArg some (mul_smul g h b)

private def withEmptyBankClass : Option (OccupiedArtinBank X o)→Joined
  | none=>none
  | some b=>occupiedJoinedClass C active ir convex overlap wide b

private theorem with_empty_bank_class_surjective :
    Function.Surjective (withEmptyBankClass C active ir convex overlap wide) := by
  rintro (_|⟨a,u⟩)
  · exact ⟨none,rfl⟩
  · obtain ⟨b,rfl⟩ := Quotient.mk_surjective u
    exact ⟨some ⟨a,b⟩,rfl⟩

include collars labels chosen in
private theorem with_empty_bank_classifier_moves (g : G) {b c : Option (OccupiedArtinBank X o)}
    (eq : withEmptyBankClass C active ir convex overlap wide b=withEmptyBankClass C active ir convex overlap wide c) :
    letI := withEmptyBankAction ir iso
    withEmptyBankClass C active ir convex overlap wide (g • b)=withEmptyBankClass C active ir convex overlap wide (g • c) := by
  let _ := withEmptyBankAction ir iso
  cases b <;> cases c
  · rfl
  · cases eq
  · cases eq
  · exact translation_preserves_joined_class C active ir convex overlap wide iso collars labels chosen g eq

@[instance_reducible] def occupiedJoinedWallAction : MulAction G Joined :=
  letI := withEmptyBankAction ir iso
  joinedWallAction (withEmptyBankClass C active ir convex overlap wide)
    (with_empty_bank_class_surjective C active ir convex overlap wide)
    (fun g _ _ eq=>with_empty_bank_classifier_moves C active ir convex overlap wide iso collars labels chosen g eq)

theorem occupied_joined_class_natural (g : G) (b : OccupiedArtinBank X o) :
    occupiedJoinedClass C active ir convex overlap wide (BMove g b)=
      (occupiedJoinedWallAction C active ir convex overlap wide iso collars labels chosen).smul g
        (occupiedJoinedClass C active ir convex overlap wide b) := by
  let _ := withEmptyBankAction ir iso
  exact joined_wall_action_moves_class (withEmptyBankClass C active ir convex overlap wide)
    (with_empty_bank_class_surjective C active ir convex overlap wide)
    (fun h _ _ eq=>with_empty_bank_classifier_moves C active ir convex overlap wide iso collars labels chosen h eq) g (some b)

theorem occupied_joined_none_fixed (g : G) :
    (occupiedJoinedWallAction C active ir convex overlap wide iso collars labels chosen).smul g none=none := by
  let _ := withEmptyBankAction ir iso
  exact (joined_wall_action_moves_class (withEmptyBankClass C active ir convex overlap wide)
    (with_empty_bank_class_surjective C active ir convex overlap wide)
    (fun h _ _ eq=>with_empty_bank_classifier_moves C active ir convex overlap wide iso collars labels chosen h eq) g none).symm

theorem occupied_joined_class_reads_coordinates (b : OccupiedArtinBank X o) :
    occupiedJoinedClass C active ir convex overlap wide b=Classify (occupiedBankCoordinates b) := by
  obtain ⟨a,b⟩ := b
  let d := b.representative
  have h : d.nativeBank b.2=b := Prod.ext (Subtype.ext b.representative_coset) rfl
  have coords : d.physicalWall=(⟨a,b.1.val⟩ : PhysicalWall E) := congrArg (Sigma.mk a) b.representative_coset
  change some ⟨a,(S a).wallClass b⟩=Classify (⟨a,b.1.val⟩,b.2)
  rw [←coords,classify_native_bank_of_edge,h]
  rfl

theorem joined_artin_parity_moves
    (g : G) (w : Joined) (x y : sites X o) :
    letI := occupiedJoinedWallAction C active ir convex overlap wide iso collars labels chosen
    classParity Classify developedBankSign (g • w) (g • x) (g • y)=
      classParity Classify developedBankSign w x y := by
  let _ := BAct
  let _ := occupiedJoinedWallAction C active ir convex overlap wide iso collars labels chosen
  rw [class_parity_uses_occupied_banks ir,class_parity_uses_occupied_banks ir]
  apply class_parity_translate
  · intro h b
    change Classify (occupiedBankCoordinates (h • b))=h • (Classify (occupiedBankCoordinates b))
    rw [←occupied_joined_class_reads_coordinates,←occupied_joined_class_reads_coordinates]
    exact occupied_joined_class_natural C active ir convex overlap wide iso collars labels chosen h b
  · intro h b u v
    have rule (z : sites X o) : occupiedBankSign (h • b) (h • z)=occupiedBankSign b z := by
      unfold occupiedBankSign
      rw [occupied_bank_halfspace_natural ir iso,Set.smul_mem_smul_set_iff]
    rw [rule,rule]

theorem translated_wall_turn_exists
    (g : G) (w : Joined) (i : I) (t : AllSelectedArtinTurns C active)
    (h : WallTurnAt C active ir convex overlap wide w i t) :
    letI := occupiedJoinedWallAction C active ir convex overlap wide iso collars labels chosen
    ∃ u : AllSelectedArtinTurns C active,WallTurnAt C active ir convex overlap wide (g • w) (g • i) u ∧
      ∀ x,g • x∈selectedTurnRegion C active u ↔ x∈selectedTurnRegion C active t := by
  let _ := occupiedJoinedWallAction C active ir convex overlap wide iso collars labels chosen
  obtain ⟨place,b,fit,read⟩ := h
  let k : OccupiedArtinBank X o := ⟨t.1,b⟩
  have hit : occupiedBankAttaches C active k t :=
    (attachment_recognized C active ir convex overlap wide b t.2).mpr fit
  obtain ⟨u,moves,_,mhit,length⟩ :=
    common_attachment_translates ir iso C active collars labels chosen g k k t hit hit
  have aligned : (BMove g k).1=u.1 := congrArg Prod.fst mhit.2.1
  generalize readBank : BMove g k = bk at aligned mhit
  obtain ⟨a,bank⟩ := bk
  obtain ⟨l,turn⟩ := u
  change a=l at aligned
  subst l
  have given : occupiedBankAttaches C active (⟨a,bank⟩ : OccupiedArtinBank X o) ⟨a,turn⟩ := mhit
  refine ⟨⟨a,turn⟩,⟨moves.trans (congrArg (g • ·) place),bank,
    (attachment_recognized C active ir convex overlap wide bank turn).mp given,?_⟩,length⟩
  have move := occupied_joined_class_natural C active ir convex overlap wide iso collars labels chosen g k
  have was : occupiedJoinedClass C active ir convex overlap wide k=w := read.symm
  rw [readBank,was] at move
  exact move.symm

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.occupied_joined_class_natural
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.joined_artin_parity_moves
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.translated_wall_turn_exists
