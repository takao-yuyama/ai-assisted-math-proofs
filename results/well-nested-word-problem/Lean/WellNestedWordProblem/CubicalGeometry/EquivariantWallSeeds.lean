import WellNestedWordProblem.CubicalGeometry.OrbitVotes

/-! An equivariant wall family with finitely many orbits and
finite separation yields a finite list of seeds on the group.
The two choices of halfspace are allowed in the existing dual. -/
namespace WellNestedWordProblem.Geometry.Walls

open MullerSchupp.GroupComparisons (GroupLaw)
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {G W V : Type} [GroupLaw G] [MulAction G W] [MulAction G V]
variable (side : W→V→Bool) (o : V)

def pulledSide (w : W) : Set G := {g | side w (g • o)=true}

theorem pulled_side_equivariant
    (natural : ∀ g : G, ∀ w : W, ∀ x : V, side (g • w) (g • x)=side w x)
    (g : G) (w : W) : shifted g (pulledSide side o w)=pulledSide side o (g • w) := by
  ext h
  change side w ((g⁻¹*h) • o)=true ↔ side (g • w) (h • o)=true
  rw [mul_smul]
  have read := natural g w (g⁻¹ • (h • o))
  rw [smul_inv_smul] at read
  exact congrArg (·=true) read.symm |>.to_iff

theorem equivariant_wall_orbits_yield_discrete_seeds (reps : List W)
    (natural : ∀ g : G, ∀ w : W, ∀ x : V, side (g • w) (g • x)=side w x)
    (local_finite : ∀ x y : V, {w : W | side w x≠side w y}.Finite) :
    CubicalCenter.Discrete (reps.map (pulledSide (G:=G) side o)) := by
  intro x y
  let separated := {w : W | side w (x • o)≠side w (y • o)}
  have finite : separated.Finite := local_finite _ _
  let halfspace := pulledSide (G:=G) side o
  apply ((finite.image halfspace).union (finite.image (fun w => (halfspace w)ᶜ))).subset
  rintro U ⟨walls,changes_⟩
  obtain ⟨seed,fromList,g,h⟩ := walls
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp fromList
  have eq := pulled_side_equivariant side o natural g w
  have pulled_separates : ∀ j : W, (changes x y (halfspace j) ∨ changes x y ((halfspace j)ᶜ)) →
      j∈separated := by
    intro j h equal
    have equality : x∈halfspace j↔y∈halfspace j := by
      change side j (x • o)=true ↔ side j (y • o)=true
      rw [equal]
    rcases h with h | h
    · exact h equality
    · exact h (not_congr equality)
  rcases h with left|right
  · rw [eq] at left
    have localChange : changes x y (halfspace (g • w)) := by rwa [left] at changes_
    exact .inl ⟨g • w,pulled_separates _ (.inl localChange),left.symm⟩
  · rw [eq] at right
    have localChange : changes x y ((halfspace (g • w))ᶜ) := by rwa [right] at changes_
    exact .inr ⟨g • w,pulled_separates _ (.inr localChange),right.symm⟩

theorem pulled_side_occurs_in_seed_orbits (reps : List W)
    (covers : ∀ w : W, ∃ v∈reps, ∃ g : G, w=g • v)
    (natural : ∀ g : G, ∀ w : W, ∀ x : V, side (g • w) (g • x)=side w x)
    (w : W) : pulledSide (G:=G) side o w∈orbits (reps.map (pulledSide (G:=G) side o)) := by
  obtain ⟨v,mem,g,rfl⟩ := covers w
  exact ⟨pulledSide side o v,List.mem_map.mpr ⟨v,mem,rfl⟩,g,
    .inl (pulled_side_equivariant side o natural g v).symm⟩

end
end WellNestedWordProblem.Geometry.Walls

#print axioms WellNestedWordProblem.Geometry.Walls.equivariant_wall_orbits_yield_discrete_seeds
