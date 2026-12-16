import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinTurnBankSpacing

/-! Within one actual turn chamber, a short route between
attachments must return to the same oriented physical bank. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge
noncomputable section

variable {L V : Type} {E : L→L→Prop} {a : L} {X : Local E V} {o : V}

theorem turn_bank_eq_of_physical_wall (u v : DevelopedEdge X o a) (same : u.physicalWall=v.physicalWall)
    (s : Bool) : u.turnBank s=v.turnBank s := by
  have start : (QuotientGroup.mk u.initial.val : Index E a)=QuotientGroup.mk v.initial.val :=
    eq_of_heq (Sigma.mk.inj_iff.mp same).2
  cases s
  · have link := QuotientGroup.eq.mp start
    have commute := central E a link
    have eq : u.terminal.val⁻¹*v.terminal.val=u.initial.val⁻¹*v.initial.val := by
      rw [u.advance,v.advance,mul_inv_rev,mul_assoc,←mul_assoc u.initial.val⁻¹ v.initial.val,←commute.eq]
      group
    have finish : (QuotientGroup.mk u.terminal.val : Index E a)=QuotientGroup.mk v.terminal.val :=
      QuotientGroup.eq.mpr (eq.symm ▸ link)
    exact congrArg (positiveWallBank X o a) finish
  · exact congrArg (positiveWallBank X o a) start

variable [Finite V]

theorem short_turn_path_returns_to_same_bank
    (ir : ¬ E a a) (radius : ℕ) (apart : WallOriginsSeparate X o (radius+2))
    (u v : DevelopedEdge X o a) (same : wall X a u.projects=wall X a v.projects)
    {C : Set (sites X o)} {walls : Set (Index E a)} {root x y : sites X o} {s t : Bool}
    (cut : (QuotientGroup.mk u.initial.val : Index E a)∈walls)
    (atX : x∈u.turnBank s) (atY : y∈v.turnBank t)
    (withinX : x∈turnChamber C walls root) (withinY : y∈turnChamber C walls root)
    (near : (metric X o).d x y≤radius) : (u.physicalWall,s)=(v.physicalWall,t) := by
  have samePhysical : u.physicalWall=v.physicalWall := by
    by_contra no
    exact (different_turn_banks_are_far radius apart u v same no atX atY).not_ge near
  have within : y∈u.turnBank t := turn_bank_eq_of_physical_wall u v samePhysical t ▸ atY
  refine Prod.ext samePhysical ?_
  by_contra wrong
  cases s <;> cases t
  · exact wrong rfl
  · exact opposite_banks_in_distinct_turn_chambers ir u C cut within atX withinY withinX
  · exact opposite_banks_in_distinct_turn_chambers ir u C cut atX within withinX withinY
  · exact wrong rfl

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.short_turn_path_returns_to_same_bank
