import WellNestedWordProblem.CubicalGeometry.EquivariantWallSeeds
import WellNestedWordProblem.CubicalGeometry.WallSeparationProperAction
import Mathlib.Data.Set.Card.Arithmetic

/-! Distinct indexed walls can restrict to the same halfspace on an
orbit. If there are finitely many orbits of indexed walls, every
nonconstant restriction has uniformly bounded multiplicity. -/
namespace WellNestedWordProblem.Geometry.Walls

open MullerSchupp.GroupComparisons (GroupLaw)
open scoped BigOperators
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {G W V : Type} [GroupLaw G] [MulAction G W] [MulAction G V]
variable (side : W→V→Bool) (o : V)

def physicalSeparators (x y : V) : Set W := {w | side w x≠side w y}

def restrictionFiber (U : Set G) : Set W := {w | pulledSide side o w=U}

omit [MulAction G W] in
private theorem restriction_fiber_finite (finite : ∀ x y,(physicalSeparators side x y).Finite)
    {U : Set G} (inside : U.Nonempty) (outside : Uᶜ.Nonempty) : (restrictionFiber side o U).Finite := by
  obtain ⟨g,mg⟩ := inside
  obtain ⟨h,nh⟩ := outside
  refine (finite (g • o) (h • o)).subset ?_
  intro w e
  change pulledSide side o w=U at e
  have yes : g∈pulledSide side o w := e ▸ mg
  have no : h∉pulledSide side o w := fun m => nh (e ▸ m)
  exact fun equal => no (show side w (h • o)=true from equal ▸ yes)

private theorem translate_restriction_fiber
    (natural : ∀ g : G,∀ w : W,∀ x : V,side (g • w) (g • x)=side w x)
    (g : G) (U : Set G) :
    (MulAction.toPerm g) '' restrictionFiber side o U = restrictionFiber side o (shifted g U) := by
  ext w
  constructor
  · rintro ⟨z,h,rfl⟩
    change pulledSide side o (g • z)=shifted g U
    rw [←pulled_side_equivariant side o natural g z,show pulledSide side o z=U from h]
  · intro m
    refine ⟨g⁻¹ • w,?_ ,smul_inv_smul g w⟩
    change pulledSide side o (g⁻¹ • w)=U
    rw [←pulled_side_equivariant side o natural g⁻¹ w,
      show pulledSide side o w=shifted g U from m,shift_inv_shift]

theorem nonconstant_restrictions_uniformly_finite (reps : List W)
    (cover : ∀ w : W,∃ w₀∈reps,∃ g : G,w=g • w₀)
    (natural : ∀ g : G,∀ w : W,∀ x : V,side (g • w) (g • x)=side w x)
    (finite : ∀ x y,(physicalSeparators side x y).Finite) :
    ∃ M : ℕ,∀ U : Set G,U.Nonempty → Uᶜ.Nonempty →
      (restrictionFiber side o U).Finite ∧ (restrictionFiber side o U).ncard≤M := by
  let cost (w : W) := (restrictionFiber (G:=G) side o (pulledSide side o w)).ncard
  refine ⟨(reps.map cost).sum,fun U inside outside => ⟨restriction_fiber_finite side o finite inside outside,?_⟩⟩
  by_cases h : (restrictionFiber side o U).Nonempty
  · obtain ⟨w,read⟩ := h
    obtain ⟨r,mem,g,rfl⟩ := cover w
    have eq : shifted g (pulledSide side o r)=U :=
      (pulled_side_equivariant side o natural g r).trans read
    rw [←eq,←translate_restriction_fiber side o natural g (pulledSide side o r),
      Set.ncard_image_of_injective _ (MulAction.toPerm g).injective]
    exact List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem mem)
  · have empty := Set.not_nonempty_iff_eq_empty.mp h
    simp only [empty,Set.ncard_empty,Nat.zero_le]

theorem physical_wall_count_le_principal_wall_count (reps : List W)
    (cover : ∀ w : W,∃ w₀∈reps,∃ g : G,w=g • w₀)
    (natural : ∀ g : G,∀ w : W,∀ x : V,side (g • w) (g • x)=side w x)
    (finite : ∀ x y,(physicalSeparators side x y).Finite) :
    let seeds := reps.map (pulledSide (G:=G) side o)
    ∃ M : ℕ,∀ g h : G,(physicalSeparators side (g • o) (h • o)).ncard≤
      M*(2*CubicalCenter.principalWallDistance seeds g h) := by
  classical
  dsimp only
  obtain ⟨M,fibers⟩ := nonconstant_restrictions_uniformly_finite side o reps cover natural finite
  refine ⟨M,fun g h => ?_⟩
  let seeds := reps.map (pulledSide (G:=G) side o)
  have discrete : CubicalCenter.Discrete seeds := equivariant_wall_orbits_yield_discrete_seeds side o reps natural finite
  let a := principal seeds g
  let b := principal seeds h
  let left := a.chosen\b.chosen
  let right := b.chosen\a.chosen
  let all := left∪right
  have reach := principal_reachable discrete g h
  have leftFinite : left.Finite := (walk_bound reach.some).1
  have rightFinite : right.Finite := (walk_bound reach.symm.some).1
  have allFinite : all.Finite := leftFinite.union rightFinite
  have nonconstant {U : Set G} (u : U∈all) : U.Nonempty ∧ Uᶜ.Nonempty := by
    have fromDiff (x y : G) (d : U∈(principal seeds x).chosen\(principal seeds y).chosen) :
        x∈U ∧ y∉U := ⟨d.1.2,fun q => d.2 ⟨d.1.1,q⟩⟩
    rcases u with l|r
    · exact ⟨⟨g,(fromDiff _ _ l).1⟩,⟨h,(fromDiff _ _ l).2⟩⟩
    · exact ⟨⟨h,(fromDiff _ _ r).1⟩,⟨g,(fromDiff _ _ r).2⟩⟩
  let pool := ⋃ U∈all,restrictionFiber side o U
  have poolFinite : pool.Finite := allFinite.biUnion (fun _ u => (fibers _ (nonconstant u).1 (nonconstant u).2).1)
  have inside : physicalSeparators side (g • o) (h • o)⊆pool := by
    intro w diff
    let U := pulledSide (G:=G) side o w
    have mem : U∈orbits seeds := pulled_side_occurs_in_seed_orbits side o reps cover natural w
    have changed : ¬(g∈U ↔ h∈U) := by
      change side w (g • o)≠side w (h • o) at diff
      change ¬(side w (g • o)=true ↔ side w (h • o)=true)
      cases eg : side w (g • o) <;> cases eh : side w (h • o) <;> simp_all
    have chosen (k : G) : U∈(principal seeds k).chosen ↔ k∈U := ⟨And.right,fun j => ⟨mem,j⟩⟩
    have separated : U∈all := by
      change (U∈a.chosen ∧ U∉b.chosen) ∨ (U∈b.chosen ∧ U∉a.chosen)
      simp only [a,b,chosen]
      tauto
    exact Set.mem_iUnion₂.mpr ⟨U,separated,rfl⟩
  have oneSum : pool.ncard≤∑ U∈allFinite.toFinset,(restrictionFiber side o U).ncard := by
    simpa only [pool,Set.Finite.mem_toFinset] using allFinite.toFinset.set_ncard_biUnion_le (restrictionFiber side o)
  have sumBound : (∑ U∈allFinite.toFinset,(restrictionFiber side o U).ncard)≤all.ncard*M := by
    calc
      _ ≤ (∑ U∈allFinite.toFinset,M) := Finset.sum_le_sum
        (fun U u => let hU := nonconstant (allFinite.mem_toFinset.mp u); (fibers U hU.1 hU.2).2)
      _ = _ := by simp [Set.ncard_eq_toFinset_card _ allFinite]
  have reverse : right.ncard=left.ncard := by
    rw [←distance_eq_walls b a rightFinite,←distance_eq_walls a b leftFinite,SimpleGraph.dist_comm]
  have cardBound : all.ncard≤2*CubicalCenter.principalWallDistance seeds g h := by
    have bound := Set.ncard_union_le left right
    rw [reverse] at bound
    change (left∪right).ncard≤2*left.ncard
    omega
  exact (Set.ncard_le_ncard inside poolFinite).trans (oneSum.trans
    (sumBound.trans (by rw [Nat.mul_comm all.ncard M]; exact Nat.mul_le_mul_left M cardBound)))

end
end WellNestedWordProblem.Geometry.Walls

#print axioms WellNestedWordProblem.Geometry.Walls.physical_wall_count_le_principal_wall_count
