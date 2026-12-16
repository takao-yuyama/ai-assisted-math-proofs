import WellNestedWordProblem.MalnormalSpecialQuotients.ActionCoverWallReadings
import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinFiniteCosets

/-! The based coset cover identifies developed sites and walls
exactly along the deck subgroup selected by the coset stabilizer. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords
open scoped Pointwise
noncomputable section

variable {L V : Type} [Finite V] {E : L→L→Prop}
variable (X : Local E V) (o : V)

local instance instMulActionSubtypeArtinMemSubgroupLoopsElemSites_wNMSQTArtinCosetWallFibres : MulAction (loops X o) (sites X o) := Development.deck X o
attribute [local instance] deckWallAction

variable (J : Subgroup (Artin E))

omit [Finite V] in
def cosetSheetBase : Artin E⧸J := QuotientGroup.mk 1

omit [Finite V] in
def cosetVoltageRead (N : FiniteIndexNormalSubgroup (Artin E)) (below : J≤N.toSubgroup) :
    Artin E⧸J → Artin E⧸N.toSubgroup :=
  fun q => (Artin.cosetMap J N.toSubgroup (MonoidHom.id _) below q)⁻¹

omit [Finite V] in
theorem coset_voltage_read (N : FiniteIndexNormalSubgroup (Artin E)) (below : J≤N.toSubgroup)
    (g : Artin E) (t : Artin E⧸J) :
    cosetVoltageRead J N below (g⁻¹ • t)=cosetVoltageRead J N below t*QuotientGroup.mk' N.toSubgroup g := by
  induction t using Quotient.inductionOn with
  | _ h =>
    let q := QuotientGroup.mk' N.toSubgroup
    change (q (g⁻¹*h))⁻¹=(q h)⁻¹*q g
    rw [map_mul,mul_inv_rev,map_inv,inv_inv]

omit [Finite V] in
theorem coset_voltage_base (N : FiniteIndexNormalSubgroup (Artin E)) (below : J≤N.toSubgroup) :
    cosetVoltageRead J N below (cosetSheetBase J)=1 := by
  change ((QuotientGroup.mk' N.toSubgroup) 1)⁻¹=1
  simp

omit [Finite V] in
private theorem coset_point_sheet (x : sites X o) :
    (actionPoint X o (cosetSheetBase J) x).2=(QuotientGroup.mk x.val⁻¹ : Artin E⧸J) := by
  change (QuotientGroup.mk (x.val⁻¹*1) : Artin E⧸J)=QuotientGroup.mk x.val⁻¹
  rw [mul_one]

theorem coset_action_point_eq (x y : sites X o) :
    actionPoint X o (cosetSheetBase J) x=actionPoint X o (cosetSheetBase J) y ↔
      ∃ k : loops X o, k.val∈J ∧ k • y=x := by
  constructor
  · intro same
    obtain ⟨k,move⟩ := (Development.deck_fibers X o x y).mp (congrArg Prod.fst same)
    have read := congrArg Prod.snd same
    rw [coset_point_sheet,coset_point_sheet] at read
    have mem := QuotientGroup.eq.mp read
    have value : k.val=x.val*y.val⁻¹ := by
      have eq : k.val*y.val=x.val := congrArg Subtype.val move
      rw [←eq,mul_inv_cancel_right]
    exact ⟨k,by rw [value]; simpa only [inv_inv] using mem,move⟩
  · rintro ⟨k,member,moved⟩
    apply Prod.ext ((Development.deck_fibers X o x y).mpr ⟨k,moved⟩)
    rw [coset_point_sheet,coset_point_sheet,QuotientGroup.eq]
    have eq : k.val*y.val=x.val := congrArg Subtype.val moved
    rw [inv_inv,←eq,mul_inv_cancel_right]
    exact member

variable {X o}

def DevelopedEdge.deckTranslate {a : L} (d : DevelopedEdge X o a) (k : loops X o) : DevelopedEdge X o a where
  initial := k • d.initial
  terminal := k • d.terminal
  advance := by
    change k.val*d.terminal.val=(k.val*d.initial.val)*gen E a
    rw [d.advance,mul_assoc]
  projects := by
    rw [(Development.deck_fibers X o _ _).mpr ⟨k,rfl⟩,(Development.deck_fibers X o _ _).mpr ⟨k,rfl⟩]
    exact d.projects

theorem coset_wall_eq_iff_deck_translate [J.FiniteIndex] {a : L}
    (u v : DevelopedEdge X o a) :
    u.actionWall (cosetSheetBase J)=v.actionWall (cosetSheetBase J) ↔
      ∃ k : loops X o, k.val∈J ∧ k • u.physicalWall=v.physicalWall := by
  let s := cosetSheetBase J
  constructor
  · intro same
    obtain ⟨h,route⟩ := (same_wall (actionCover X (Artin E⧸J)) a _ _).mp same
    let g := LabelRestriction.inclusion E (DoubleDot.link E a) h
    have inside : g∈linkGroup E a := by
      change g∈Artin.inducedSubgroup E (DoubleDot.link E a)
      rw [←LabelRestriction.range_eq]
      exact ⟨h,rfl⟩
    obtain ⟨p,read,atV⟩ := lift_actionCover_path X o s u.initial
      (LabelRestriction.extend_path (DoubleDot.link E a) (actionCover X (Artin E⧸J)) route)
    obtain ⟨k,member,moved⟩ := (coset_action_point_eq X o J v.initial p).mp atV.symm
    refine ⟨k,member,congrArg (Sigma.mk a) (QuotientGroup.eq.mpr ?_)⟩
    change ((k.val*u.initial.val)⁻¹*v.initial.val)∈linkGroup E a
    have eq : k.val*p.val=v.initial.val := congrArg Subtype.val moved
    rwa [←eq,read,show (k.val*u.initial.val)⁻¹*(k.val*(u.initial.val*g))=g by group]
  · rintro ⟨k,member,physical⟩
    let d := u.deckTranslate k
    have start : actionPoint X o s d.initial=actionPoint X o s u.initial :=
      (coset_action_point_eq X o J _ _).mpr ⟨k,member,rfl⟩
    have end_ : actionPoint X o s d.terminal=actionPoint X o s u.terminal :=
      (coset_action_point_eq X o J _ _).mpr ⟨k,member,rfl⟩
    have fixed := actionWall_of_edge_projection X o s d (u.actionEdge s) start end_
    have same : (QuotientGroup.mk d.initial.val : Index E a)=QuotientGroup.mk v.initial.val :=
      eq_of_heq (Sigma.mk.inj_iff.mp physical).2
    exact fixed.symm.trans (same_physical_wall_gives_same_action_wall X o s d v same)

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.coset_action_point_eq
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.coset_wall_eq_iff_deck_translate
