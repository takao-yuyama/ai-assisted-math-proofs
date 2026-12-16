import WellNestedWordProblem.CubicalGeometry.TreeWallsFiniteStabilizers
import WellNestedWordProblem.MalnormalSpecialQuotients.OrientedOuterCollarActions
import WellNestedWordProblem.CubicalGeometry.CoarsenedWallAction

/-! Proper separation at one interior site is sufficient for the
whole collared space, including its exterior boundary sites. -/
namespace WellNestedWordProblem.Geometry.Walls

open WellNestedWordProblem.MalnormalSpecialQuotients WellNestedWordProblem.Geometry
noncomputable section

variable {G S W : Type} [Group G] [MulAction G S] [MulAction G W]
variable (side : W→S→Bool)
variable (natural : ∀ (g : G) w x,side (g • w) (g • x)=side w x)
variable (finite : ∀ x y,(physicalSeparators side x y).Finite)

include natural finite in
theorem proper_wall_separation_at_every_site (base : S)
    (proper : ∀ r,{g : G | (physicalSeparators side base (g • base)).ncard≤r}.Finite) :
    ∀ x r,{g : G | (physicalSeparators side x (g • x)).ncard≤r}.Finite := by
  intro x r
  let d := (physicalSeparators side base x).ncard
  let e := (physicalSeparators side x base).ncard
  apply (proper (d+r+e)).subset
  intro g bound
  have eq : (physicalSeparators side (g • x) (g • base)).ncard=(physicalSeparators side x base).ncard := by
    have same : (MulAction.toPerm g) '' physicalSeparators side x base=
        physicalSeparators side (g • x) (g • base) := by
      ext y
      constructor
      · rintro ⟨a,hit,rfl⟩
        change side (g • a) (g • x)≠side (g • a) (g • base)
        rw [natural,natural]
        exact hit
      · intro hit
        obtain ⟨a,rfl⟩ := (MulAction.toPerm g).surjective y
        refine ⟨a,?_,rfl⟩
        change side (g • a) (g • x)≠side (g • a) (g • base) at hit
        rw [natural,natural] at hit
        exact hit
    rw [←same,Set.ncard_image_of_injective _ (MulAction.toPerm g).injective]
  have h₁ := physical_wall_triangle side finite base x (g • x)
  have h₂ := physical_wall_triangle side finite base (g • x) (g • base)
  change (physicalSeparators side x (g • x)).ncard≤r at bound
  change (physicalSeparators side base (g • base)).ncard≤d+r+e
  dsimp only [d,e]
  omega

variable {V I U : Type} {C : I→Set V} (parity : U→V→ZMod 2) (turn : U→I→Set V)

theorem inner_wall_separator_count_le_oriented
    (finite : ∀ x y : CollaredSites C,(physicalSeparators (orientedOuterWallSign (C:=C) parity turn) x y).Finite)
    (x y : V) :
    (physicalSeparators (fun w u=>decide (parity w u=1)) x y).ncard≤
      (physicalSeparators (orientedOuterWallSign (C:=C) parity turn) (.inl x) (.inl y)).ncard := by
  let embed (w : U) : U×ZMod 2 := (w,1)
  have sub : embed '' physicalSeparators (fun w u=>decide (parity w u=1)) x y ⊆
      physicalSeparators (orientedOuterWallSign (C:=C) parity turn) (.inl x) (.inl y) := by
    rintro _ ⟨w,h,rfl⟩
    change decide (parity w x=1)≠decide (parity w y=1) at h
    change decide (parity w x+0=1)≠decide (parity w y+0=1)
    simpa only [add_zero] using h
  have h := Set.ncard_le_ncard sub (finite (.inl x) (.inl y))
  rw [Set.ncard_image_of_injective _ (show Function.Injective embed from fun _ _ eq=>congrArg Prod.fst eq)] at h
  exact h

end
end WellNestedWordProblem.Geometry.Walls

#print axioms WellNestedWordProblem.Geometry.Walls.proper_wall_separation_at_every_site
#print axioms WellNestedWordProblem.Geometry.Walls.inner_wall_separator_count_le_oriented
