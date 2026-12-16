import WellNestedWordProblem.CubicalGeometry.OuterCollarWallSides
import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinStrongCollarGeometry

/-! Each joined wall has at most one turn in a given collar.
Each point of a collar is in at most one turn for each finite
hyperplane label. These facts make the outer signs well-defined
and their corrections locally finite. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Walls WellNestedWordProblem.Geometry.TriangleCore
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot
open WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts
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
local notation "Joined" => (ArtinBankWallType (fun a=>BankTurnGeometry.wallSetoid (S a)))

abbrev AllSelectedArtinTurns := Σ a,SelectedArtinTurns X o a C (active a)

def WallTurnAt (c : Joined) (i : I) (t : AllSelectedArtinTurns C active) : Prop :=
  t.2.1=i ∧ ∃ b : ArtinNativeBank X o t.1,(S t.1).attach b t.2 ∧ c=some ⟨t.1,(S t.1).wallClass b⟩

theorem wall_turn_at_unique
    (back : ∀ a i,(S a).NoBacktrackingAt i)
    {c : Joined} {i : I} {t u : AllSelectedArtinTurns C active}
    (first : WallTurnAt C active ir convex overlap wide c i t)
    (second : WallTurnAt C active ir convex overlap wide c i u) : t=u := by
  obtain ⟨a,t⟩ := t
  obtain ⟨b,u⟩ := u
  obtain ⟨ti,p,hp,cp⟩ := first
  obtain ⟨ui,q,hq,cq⟩ := second
  have joined := Option.some.inj (cp.symm.trans cq)
  have gen : a=b := (Sigma.mk.inj_iff.mp joined).1
  subst b
  have same := eq_of_heq (Sigma.mk.inj_iff.mp joined).2
  have touches : ((S a).bank q∩C t.1).Nonempty := by
    obtain ⟨x,hx⟩ := (S a).interface hq
    have inner : x∈C u.1 := (S a).inside u hx.2
    exact ⟨x,hx.1,(ui.trans ti.symm) ▸ inner⟩
  have atT : (S a).attach q t :=
    (S a).attaches_of_same_wall_at_collar (back a t.1) hp same touches
  exact congrArg (Sigma.mk a) ((S a).unique atT hq (ti.trans ui.symm))

def selectedTurnSetForWall (c : Joined) (i : I) : Set (sites X o) :=
  if h : ∃ t,WallTurnAt C active ir convex overlap wide c i t then (S h.choose.1).turn h.choose.2 else ∅

set_option maxHeartbeats 1000000 in
theorem selected_turn_set_of_assigned_turn
    (back : ∀ a i,(S a).NoBacktrackingAt i)
    {c : Joined} {i : I} {t : AllSelectedArtinTurns C active}
    (ref : WallTurnAt C active ir convex overlap wide c i t) :
    selectedTurnSetForWall C active ir convex overlap wide c i=(S t.1).turn t.2 := by
  unfold selectedTurnSetForWall
  split
  · rename_i present
    exact congrArg (fun u : AllSelectedArtinTurns C active=>(S u.1).turn u.2)
      (wall_turn_at_unique C active ir convex overlap wide back present.choose_spec ref)
  · rename_i absent
    have chosen : ∃ u,WallTurnAt C active ir convex overlap wide c i u := ⟨t,ref⟩
    exact (absent chosen).elim

omit [Finite V] in
theorem equal_selected_turns_of_common_label_and_point
    {t u : AllSelectedArtinTurns C active} {x : sites X o}
    (collars : t.2.1=u.2.1) (labels : t.2.2.val.1=u.2.2.val.1)
    (first : x∈t.2.2.val.2) (second : x∈u.2.2.val.2) : t=u := by
  obtain ⟨a,i,A⟩ := t
  obtain ⟨b,j,B⟩ := u
  change i=j at collars
  subst j
  obtain ⟨d,dlabel,r,_,dset⟩ := A.property
  obtain ⟨e,elabel,s,_,eset⟩ := B.property
  have label : wall X a d.projects=wall X b e.projects := dlabel.trans (labels.trans elabel.symm)
  have sameDir : a=b := congrArg (DoubleDot.color X) label
  subst b
  change x∈A.val.2 at first
  change x∈B.val.2 at second
  have sameCuts := selected_turn_cuts_depend_only_on_label (active a i) d e label
  rw [dset] at first
  rw [eset] at second
  change x∈turnChamber (C i) (selectedTurnCuts (active a i) e) s at second
  rw [←sameCuts] at second
  have sameSets := equal_turn_chambers_of_shared_point (C i) (selectedTurnCuts (active a i) d) first second
  have sameAB : A=B := Subtype.ext (Prod.ext labels (dset.trans (sameSets.trans ((congrArg
    (fun cuts=>turnChamber (C i) cuts s) sameCuts).trans eset.symm))))
  exact congrArg (fun U=> (⟨a,⟨i,U⟩⟩ : AllSelectedArtinTurns C active)) sameAB

theorem selected_turn_corrections_finite [Finite L] (i : I) (x : sites X o) :
    {c : Joined | x∈selectedTurnSetForWall C active ir convex overlap wide c i}.Finite := by
  let pool := {c : Joined // x∈selectedTurnSetForWall C active ir convex overlap wide c i}
  have turnFor (p : pool) : ∃ t,WallTurnAt C active ir convex overlap wide p.val i t := by
    by_contra no
    have hit := p.property
    unfold selectedTurnSetForWall at hit
    rw [dite_eq_right no] at hit
    exact hit
  let t (p : pool) := (turnFor p).choose
  have inside (p : pool) : x∈(t p).2.2.val.2 := by
    have hit := p.property
    unfold selectedTurnSetForWall at hit
    rwa [dite_eq_left (turnFor p)] at hit
  let f (p : pool) := (t p).2.2.val.1
  have inject : Function.Injective f := by
    intro p q same
    have facP := (turnFor p).choose_spec
    have facQ := (turnFor q).choose_spec
    have collars : (t p).2.1=(t q).2.1 := facP.1.trans facQ.1.symm
    have eq := equal_selected_turns_of_common_label_and_point C active collars same (inside p) (inside q)
    change WallTurnAt C active ir convex overlap wide p.val i (t p) at facP
    change WallTurnAt C active ir convex overlap wide q.val i (t q) at facQ
    rw [←eq] at facQ
    obtain ⟨_,a,ha,ca⟩ := facP
    obtain ⟨_,b,hb,cb⟩ := facQ
    have equal := (S (t p).1).wall_class_of_common_turn ha hb
    exact Subtype.ext (ca.trans ((congrArg (fun cl : (S (t p).1).Wall=>(some ⟨(t p).1,cl⟩ : Joined)) equal).trans cb.symm))
  let _ : Finite (Hyperplane X) := Finite.of_surjective (Quot.mk (opposite X)) Quot.mk_surjective
  exact @Set.toFinite _ _ (Finite.of_injective f inject)

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.wall_turn_at_unique
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.selected_turn_corrections_finite
