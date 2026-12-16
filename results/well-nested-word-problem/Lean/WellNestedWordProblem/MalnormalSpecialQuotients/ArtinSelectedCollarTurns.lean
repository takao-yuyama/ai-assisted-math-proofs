import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinBankWallClasses

/-! For each collar, use only the selected elevations in each
finite wall's cut. Unselected banks remain available to carry
horizontal walls through the outer side. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Walls WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords
open WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge
noncomputable section

variable {L V I : Type} {E : L→L→Prop} {X : Local E V} {o : V} {a : L}

def selectedTurnCuts (p : Index E a→Prop) (d : DevelopedEdge X o a) : Set (Index E a) :=
  turnCuts d ∩ {c | p c}

theorem selected_turn_cuts_depend_only_on_label (p : Index E a→Prop)
    (d e : DevelopedEdge X o a) (same : wall X a d.projects=wall X a e.projects) :
    selectedTurnCuts p d=selectedTurnCuts p e :=
  congrArg (· ∩ {c | p c}) (turn_cuts_depend_only_on_label d e same)

variable [Finite V]

theorem developed_physical_wall_has_unique_label (d u : DevelopedEdge X o a)
    (same : u.physicalWall=d.physicalWall) : wall X a u.projects=wall X a d.projects := by
  let π : Artin E→*PUnit := 1
  have eq : (QuotientGroup.mk u.initial.val : Index E a)=QuotientGroup.mk d.initial.val :=
    eq_of_heq (Sigma.mk.inj_iff.mp same).2
  exact congrArg (forgetWall X π) (same_physical_wall_gives_same_finite_wall X π o u d eq)

theorem selected_turn_cut_of_edge (p : Index E a→Prop) (d u : DevelopedEdge X o a) :
    (QuotientGroup.mk u.initial.val : Index E a)∈selectedTurnCuts p d ↔
      wall X a u.projects=wall X a d.projects ∧ p (QuotientGroup.mk u.initial.val) := by
  constructor
  · rintro ⟨⟨v,read,origin⟩,active⟩
    have same : u.physicalWall=v.physicalWall := congrArg (Sigma.mk a) origin.symm
    exact ⟨(developed_physical_wall_has_unique_label v u same).trans read,active⟩
  · rintro ⟨same,active⟩
    exact ⟨⟨u,same,rfl⟩,active⟩

abbrev SelectedArtinTurns (X : Local E V) (o : V) (a : L) (C : I→Set (sites X o))
    (active : I→Index E a→Prop) :=
  ArtinTurnPiecesOn X o a C (fun i=>selectedTurnCuts (active i))

def selectedArtinCollarWallGeometry (ir : ¬ E a a) (δ M : ℕ)
    (C : I→Set (sites X o)) (active : I→Index E a→Prop)
    (convex : ∀ i,Convex (metric X o) (C i))
    (overlap : ∀ {i j},i≠j → OverlapBound (metric X o) (C i) (C j) (4*δ) M)
    (wide : WallOriginsSeparate X o (collarTurnThreshold δ (2*δ+1) M+2)) :
    BankTurnGeometry (metric X o) (ArtinNativeBank X o a) (SelectedArtinTurns X o a C active) I δ M :=
  artinCollarWallGeometryOn ir δ M C (fun i=>selectedTurnCuts (active i))
    (fun i=>selected_turn_cuts_depend_only_on_label (active i)) active
    (fun i u d read pick=>(selected_turn_cut_of_edge (active i) d u).mpr ⟨read,pick⟩)
    convex overlap wide

def selectedTurnOf (C : I→Set (sites X o)) (active : I→Index E a→Prop) (i : I)
    (d : DevelopedEdge X o a) (r : sites X o) (inside : r∈C i) :
    SelectedArtinTurns X o a C active :=
  ⟨i,⟨(wall X a d.projects,turnChamber (C i) (selectedTurnCuts (active i) d) r),
    ⟨d,rfl,r,inside,rfl⟩⟩⟩

theorem native_bank_attaches_iff_endpoint (ir : ¬ E a a)
    (C : I→Set (sites X o)) (active : I→Index E a→Prop) (i : I)
    (d u : DevelopedEdge X o a) (r : sites X o) (root : r∈C i) (s : Bool)
    (inCollar : u.bankEndpoint s∈C i) :
    artinBankAttachesOn C (fun j=>selectedTurnCuts (active j)) active (u.nativeBank s)
      (selectedTurnOf C active i d r root) ↔
    (QuotientGroup.mk u.initial.val : Index E a)∈selectedTurnCuts (active i) d ∧
      u.bankEndpoint s∈turnChamber (C i) (selectedTurnCuts (active i) d) r := by
  let B := u.nativeBank s
  let U := turnChamber (C i) (selectedTurnCuts (active i) d) r
  have sameLabel := developed_physical_wall_has_unique_label u B.representative
    (u.bank_representative_physical s)
  change (active i _ ∧ wall X a B.representative.projects=wall X a d.projects ∧
    (B.sites∩U).Nonempty) ↔ _ ∧ u.bankEndpoint s∈U
  rw [sameLabel,selected_turn_cut_of_edge]
  constructor
  · rintro ⟨turns,labels,z,inBank,inTurn⟩
    have endpoint := u.endpoint_on_own_bank s
    rw [u.native_bank_sites] at inBank endpoint
    exact ⟨⟨labels,turns⟩,turn_chamber_of_same_bank ir inTurn inCollar (inBank.trans endpoint.symm)⟩
  · rintro ⟨⟨labels,turns⟩,inTurn⟩
    exact ⟨turns,labels,u.bankEndpoint s,u.endpoint_on_own_bank s,inTurn⟩

omit [Finite V] in
theorem selected_chamber_membership_changes_iff
    {b : L} {C : Set (sites X o)} {r : sites X o}
    (cuts : Set (Index E a)) (u : DevelopedEdge X o b)
    (hx : u.initial∈C) (hy : u.terminal∈C) :
    ¬ (u.initial∈turnChamber C cuts r ↔ u.terminal∈turnChamber C cuts r) ↔
      (∃ q∈cuts, (⟨a,q⟩ : PhysicalWall E)=u.physicalWall) ∧
        (u.initial∈turnChamber C cuts r ∨ u.terminal∈turnChamber C cuts r) := by
  let U := turnChamber C cuts r
  have one (q : Index E a) :
      physicalSide E a q u.initial.val≠physicalSide E a q u.terminal.val ↔
        (⟨a,q⟩ : PhysicalWall E)=u.physicalWall := by
    change (⟨a,q⟩ : PhysicalWall E)∈physicalSeparators (developedArtinSign (X:=X) (o:=o))
      u.initial u.terminal ↔ _
    rw [developed_artin_edge_crosses_its_wall (⟨b,u⟩ : ArtinDevelopedEdge X o)]
    exact Set.mem_singleton_iff
  classical
  change ¬ (u.initial∈U ↔ u.terminal∈U) ↔ _
  constructor
  · intro diff
    have cut : ∃ q∈cuts,(⟨a,q⟩ : PhysicalWall E)=u.physicalWall := by
      by_contra! none
      apply diff
      have unchanged (q : Index E a) (h : q∈cuts) :
          physicalSide E a q u.initial.val=physicalSide E a q u.terminal.val := by
        by_contra ne
        exact none q h ((one q).mp ne)
      exact ⟨fun h=>⟨hy,fun q mark=>(unchanged q mark).symm.trans (h.2 q mark)⟩,
        fun h=>⟨hx,fun q mark=>(unchanged q mark).trans (h.2 q mark)⟩⟩
    exact ⟨cut,by tauto⟩
  · rintro ⟨⟨q,mark,hit⟩,present⟩ same
    have both : u.initial∈U ∧ u.terminal∈U :=
      present.elim (fun h=>⟨h,same.mp h⟩) (fun h=>⟨same.mpr h,h⟩)
    exact (one q).mpr hit ((both.1.2 q mark).trans (both.2.2 q mark).symm)

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.native_bank_attaches_iff_endpoint
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.selected_chamber_membership_changes_iff
