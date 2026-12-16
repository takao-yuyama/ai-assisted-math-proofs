import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinOuterCollarWallSides
import WellNestedWordProblem.MalnormalSpecialQuotients.OrientedOuterCollarActions

/-! Equivariant transport of native banks and turns induces the
action on joined walls and preserves the outer collar correction. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts

noncomputable section

variable {G B W : Type} [Group G] [MulAction G B]
variable (classify : B→W) (onto : Function.Surjective classify)
variable (moves : ∀ (g : G) {b c : B},classify b=classify c → classify (g • b)=classify (g • c))

include onto moves in
@[instance_reducible] def joinedWallAction : MulAction G W where
  smul g w := classify (g • (onto w).choose)
  one_smul w := by
    change classify ((1 : G) • (onto w).choose)=w
    rw [one_smul,(onto w).choose_spec]
  mul_smul g h w := by
    let u := classify (h • (onto w).choose)
    change classify ((g*h) • (onto w).choose)=classify (g • (onto u).choose)
    rw [mul_smul]
    exact moves g (onto u).choose_spec.symm

theorem joined_wall_action_moves_class (g : G) (b : B) :
    letI := joinedWallAction classify onto moves
    classify (g • b)=g • classify b := by
  let _ := joinedWallAction classify onto moves
  change classify (g • b)=classify (g • (onto (classify b)).choose)
  exact moves g (onto (classify b)).choose_spec.symm

end
end WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts


namespace WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts

variable {G J T I V : Type} [Group G] [MulAction G J] [MulAction G T] [MulAction G I] [MulAction G V]

theorem selected_turn_sets_equivariant
    (assign : J→I→T→Prop) (region : T→Set V) (turn : J→I→Set V)
    (reads : ∀ {j i t},assign j i t → turn j i=region t)
    (empty : ∀ {j i},(¬∃ t,assign j i t) → turn j i=∅)
    (moves : ∀ (g : G) j i t,assign (g • j) (g • i) (g • t) ↔ assign j i t)
    (occupies : ∀ (g : G) t (x : V),g • x∈region (g • t) ↔ x∈region t)
    (g : G) (j : J) (i : I) (x : V) :
    g • x∈turn (g • j) (g • i) ↔ x∈turn j i := by
  classical
  by_cases found : ∃ t,assign j i t
  · obtain ⟨t,fits⟩ := found
    rw [reads fits,reads ((moves g j i t).mpr fits)]
    exact occupies g t x
  · have other : ¬∃ t,assign (g • j) (g • i) t := by
      rintro ⟨t,fits⟩
      obtain ⟨r,eq⟩ := (MulAction.toPerm g).surjective t
      have fit : assign (g • j) (g • i) (g • r) := by
        change g • r=t at eq
        rwa [eq]
      exact found ⟨r,(moves g j i r).mp fit⟩
    rw [empty found,empty other]
    simp

end WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts.joined_wall_action_moves_class
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts.selected_turn_sets_equivariant
