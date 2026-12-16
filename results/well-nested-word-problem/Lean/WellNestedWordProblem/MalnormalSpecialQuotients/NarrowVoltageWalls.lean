import WellNestedWordProblem.MalnormalSpecialQuotients.FiniteWallCoarsening

/-! In a spread coarse voltage quotient, two nearby fine wall
labels with the same coarse label already agree. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords
noncomputable section
variable {L V Q P : Type} [Finite V] [Group Q] [Group P] {E : L→L→Prop}
variable (X : Local E V) (o : V)

def VoltageSeparatesNearWalls (ρ : Artin E→*Q) (R : ℕ) : Prop :=
  ∀ (a : L) (u v : DevelopedEdge X o a), (metric X o).d u.initial v.initial≤R →
    u.finiteWall ρ=v.finiteWall ρ →
    (QuotientGroup.mk u.initial.val : Index E a)=QuotientGroup.mk v.initial.val

def NarrowVoltageWalls (ρ : Artin E→*Q) (R : ℕ) (S : Set (Hyperplane (finiteCover X ρ))) : Prop :=
  ∀ h∈S, ∀ k∈S, ∃ (a b : L) (u : DevelopedEdge X o a) (v : DevelopedEdge X o b),
    u.finiteWall ρ=h ∧ v.finiteWall ρ=k ∧ (metric X o).d u.initial v.initial≤R

omit [Finite V] in
theorem voltage_spread_separates_near_walls
    (ρ : Artin E→*Q) (R : ℕ)
    (wide : ∀ (a:L) (g k:Artin E) (u v u' v':V)
      (e:(finiteCover X ρ).edge a (u,ρ g) (v,ρ (g*gen E a)))
      (f:(finiteCover X ρ).edge a (u',ρ k) (v',ρ (k*gen E a))),
      wall (finiteCover X ρ) a e=wall (finiteCover X ρ) a f→
      (wordMetric E).d g k≤R→(QuotientGroup.mk g:Index E a)=QuotientGroup.mk k) :
    VoltageSeparatesNearWalls X o ρ R := by
  intro a u v close same
  exact wide a _ _ _ _ _ _ _ _ same close

theorem fine_wall_equal_on_narrow_set [Finite Q] (ρ : Artin E→*Q) (σ : Artin E→*P)
    (π : Q→*P) (commutes : ∀ x, π (ρ x)=σ x) (R : ℕ)
    (small : VoltageSeparatesNearWalls X o σ R)
    (S : Set (Hyperplane (finiteCover X ρ))) (narrow : NarrowVoltageWalls X o ρ R S)
    {a : L} (u v : DevelopedEdge X o a) (left : u.finiteWall ρ∈S) (right : v.finiteWall ρ∈S)
    (same : u.finiteWall σ=v.finiteWall σ) : u.finiteWall ρ=v.finiteWall ρ := by
  obtain ⟨b,c,x,y,readX,readY,close⟩ := narrow _ left _ right
  have colourX : b=a := congrArg (DoubleDot.color (finiteCover X ρ)) readX
  have colourY : c=a := congrArg (DoubleDot.color (finiteCover X ρ)) readY
  subst b
  subst c
  have coarseX : x.finiteWall σ=u.finiteWall σ := by
    have read := congrArg (mapWall (voltageCoarsening X ρ σ π commutes)) readX
    simpa only [coarsening_wall_label] using read
  have coarseY : y.finiteWall σ=v.finiteWall σ := by
    have read := congrArg (mapWall (voltageCoarsening X ρ σ π commutes)) readY
    simpa only [coarsening_wall_label] using read
  have physical := small a x y close (coarseX.trans (same.trans coarseY.symm))
  exact readX.symm.trans ((same_physical_wall_gives_same_finite_wall X ρ o x y physical).trans readY)

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.fine_wall_equal_on_narrow_set
