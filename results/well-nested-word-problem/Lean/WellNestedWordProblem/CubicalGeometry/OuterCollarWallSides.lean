import WellNestedWordProblem.CubicalGeometry.CollarWallParity

/-! The outer side of a collar adds the indicator of the turn
chamber to the joined wall's parity. If only finitely many
chambers contain a given collar point, the enlarged wallspace
still has finitely many separators for each pair. -/
namespace WellNestedWordProblem.Geometry.Walls

open scoped Classical
noncomputable section

variable {V W I : Type}

abbrev CollaredSites (C : I→Set V) := V⊕((i : I)×(C i))

def collaredSite {C : I→Set V} (x : CollaredSites C) : V :=
  Sum.elim id (fun p=>p.2.val) x

def collaredTurnOffset {C : I→Set V} (turn : W→I→Set V) (w : W) (x : CollaredSites C) : ZMod 2 :=
  Sum.elim (fun _=>0) (fun p=>chamberFlag (turn w p.1) p.2.val) x

def correctedWallParity {C : I→Set V} (side : W→V→ZMod 2)
    (turn : W→I→Set V) (w : W) (x : CollaredSites C) : ZMod 2 :=
  side w (collaredSite x)+collaredTurnOffset turn w x

def correctedWallSide {C : I→Set V} (side : W→V→ZMod 2)
    (turn : W→I→Set V) (w : W) (x : CollaredSites C) : Bool :=
  decide (correctedWallParity side turn w x=1)

theorem corrected_wall_parity_on_outer_collar {C : I→Set V} (side : W→V→ZMod 2)
    (turn : W→I→Set V) (w : W) (i : I) (x y : C i)
    (reads : side w y.val=side w x.val+chamberFlag (turn w i) x.val-chamberFlag (turn w i) y.val) :
    correctedWallParity side turn w (.inr ⟨i,x⟩)=correctedWallParity side turn w (.inr ⟨i,y⟩) := by
  change side w x.val+chamberFlag (turn w i) x.val=side w y.val+chamberFlag (turn w i) y.val
  rw [reads,sub_add_cancel]

theorem corrected_wall_parity_of_unturned_collar {C : I→Set V} (side : W→V→ZMod 2)
    (turn : W→I→Set V) (w : W) (i : I) (x : C i) (unturned : turn w i=∅) :
    correctedWallParity side turn w (.inr ⟨i,x⟩)=side w x.val := by
  change side w x.val+chamberFlag (turn w i) x.val=side w x.val
  simp [unturned,chamberFlag]

theorem corrected_wall_separators_finite {C : I→Set V} (side : W→V→ZMod 2) (turn : W→I→Set V)
    (old : ∀ x y : V,{w | side w x≠side w y}.Finite)
    (locallyFinite : ∀ i (x : C i),{w | x.val∈turn w i}.Finite)
    (x y : CollaredSites C) :
    (physicalSeparators (correctedWallSide side turn) x y).Finite := by
  have patches (z : CollaredSites C) : {w | collaredTurnOffset turn w z≠0}.Finite := by
    cases z with
    | inl u => simp [collaredTurnOffset]
    | inr u =>
      obtain ⟨i,u⟩ := u
      apply (locallyFinite i u).subset
      intro w h
      by_contra! absent
      change u.val∉turn w i at absent
      exact h (by simp [collaredTurnOffset,chamberFlag,absent])
  refine (((old (collaredSite x) (collaredSite y)).union (patches x)).union (patches y)).subset ?_
  intro w separates
  by_contra outside
  have original : side w (collaredSite x)=side w (collaredSite y) :=
    not_not.mp (fun h=>outside (.inl (.inl h)))
  have left : collaredTurnOffset turn w x=0 := not_not.mp (fun h=>outside (.inl (.inr h)))
  have right : collaredTurnOffset turn w y=0 := not_not.mp (fun h=>outside (.inr h))
  apply separates
  simp [correctedWallSide,correctedWallParity,original,left,right]

end
end WellNestedWordProblem.Geometry.Walls

#print axioms WellNestedWordProblem.Geometry.Walls.corrected_wall_separators_finite
