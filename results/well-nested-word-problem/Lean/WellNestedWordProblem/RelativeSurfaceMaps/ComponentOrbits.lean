import WellNestedWordProblem.RelativeSurfaceMaps.ForestComponents
import WNBassGeneration

/-! Orbit decomposition over components and finite generation of
their stabilizers. These pass from the copied forest to its finite
graphs of groups. -/

namespace WellNestedWordProblem.GraphPair.Whitehead.BoundaryCut

open Function

noncomputable section

variable {G X Y : Type} [Group G] [MulAction G X] [MulAction G Y]
variable (site : X → Y) (move : ∀ (g : G) (x : X), site (g • x) = g • site x)

local notation "Orbit" => MulAction.orbitRel.Quotient G

def orbitProjection : Orbit X → Orbit Y :=
  Quotient.map site (by
    intro x y h
    obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp h)
    exact MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr ⟨g, (move g y).symm⟩))

abbrev LocalOrbits (q : Orbit Y) :=
  letI := fiberAction site move q.out
  MulAction.orbitRel.Quotient (MulAction.stabilizer G q.out) (Fiber site q.out)

def orbitInclusion (q : Orbit Y) : LocalOrbits site move q → Orbit X := by
  letI := fiberAction site move q.out
  refine Quotient.map Subtype.val ?_
  intro x y h
  obtain ⟨g, eq⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp h)
  exact MulAction.orbitRel_apply.mpr
    (MulAction.mem_orbit_iff.mpr ⟨(g : G), congrArg Subtype.val eq⟩)

theorem orbit_projection_inclusion (q : Orbit Y) (i : LocalOrbits site move q) :
    orbitProjection site move (orbitInclusion site move q i) = q := by
  induction i using Quotient.inductionOn with
  | _ x =>
    change (⟦site x.val⟧ : Orbit Y) = q
    rw [x.property]
    exact q.out_eq

set_option maxHeartbeats 1200000 in
/-- Orbits over an equivariant projection decompose as the disjoint
union of stabilizer orbits over representatives of the base orbits. -/
def orbitFibers : (Σ q : Orbit Y, LocalOrbits site move q) ≃ Orbit X := by
  let read (i : Σ q : Orbit Y, LocalOrbits site move q) := orbitInclusion site move i.1 i.2
  apply Equiv.ofBijective read
  constructor
  · rintro ⟨i, x⟩ ⟨j, y⟩ eq
    have same := congrArg (orbitProjection site move) eq
    change orbitProjection site move (orbitInclusion site move i x) =
      orbitProjection site move (orbitInclusion site move j y) at same
    rw [orbit_projection_inclusion, orbit_projection_inclusion] at same
    subst j
    suffices h : x = y from congrArg (Sigma.mk i) h
    let _ := fiberAction site move i.out
    induction x using Quotient.inductionOn with
    | _ u =>
      induction y using Quotient.inductionOn with
      | _ v =>
        change (⟦u.val⟧ : Orbit X) = ⟦v.val⟧ at eq
        obtain ⟨g, hit⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp (Quotient.exact eq))
        have fixed : g • i.out = i.out := by
          calc
            g • i.out = g • site v.val := congrArg (g • ·) v.property.symm
            _ = site (g • v.val) := (move g v.val).symm
            _ = i.out := (congrArg site hit).trans u.property
        exact Quotient.sound
          (MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr ⟨⟨g, fixed⟩, Subtype.ext hit⟩))
  · intro x
    obtain ⟨u, rfl⟩ := Quotient.exists_rep x
    let q : Orbit Y := ⟦site u⟧
    obtain ⟨g, eq⟩ := MulAction.mem_orbit_iff.mp
      (MulAction.orbitRel_apply.mp (Quotient.exact q.out_eq.symm))
    have at_ : site (g⁻¹ • u) = q.out := by rw [move, ← eq, inv_smul_smul]
    let _ := fiberAction site move q.out
    refine ⟨⟨q, ⟦⟨g⁻¹ • u, at_⟩⟧⟩, ?_⟩
    change (⟦g⁻¹ • u⟧ : Orbit X) = ⟦u⟧
    exact Quotient.sound (MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr ⟨g⁻¹, rfl⟩))

@[simp] theorem orbit_fibers_projection (q : Orbit Y) (i : LocalOrbits site move q) :
    orbitProjection site move (orbitFibers site move ⟨q, i⟩) = q :=
  orbit_projection_inclusion site move q i

end

end WellNestedWordProblem.GraphPair.Whitehead.BoundaryCut

namespace WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies

open MullerSchupp.GroupTree WellNestedWordProblem.BassSerre WNPlane.FreeFactors
attribute [local instance] WNPlane.projectInstance

variable {G V : Type} [Group G] {t : Rooted V} {a : Action G V t} (d : Domain a)

/-- A tree action with finite vertex and edge orbit sets and finitely
generated vertex groups gives a finitely generated acting group. -/
theorem fg_of_finite_quotient [Finite (Orbit a)] [Finite (EdgeClass a)]
    (local_fg : ∀ q : Orbit a, Group.FG (Fix a (d.point q))) : Group.FG G := by
  classical
  let _ := Fintype.ofFinite (Orbit a)
  let _ := Fintype.ofFinite (EdgeClass a)
  choose f hf using fun q => Group.fg_def.mp (local_fg q)
  let localSet : Finset G := Finset.univ.biUnion
    (fun q : Orbit a => (f q).image (fun x : Fix a (d.point q) => x.val))
  let edges : Finset G := Finset.univ.image (generator d)
  let all := localSet ∪ edges
  refine Group.fg_def.mpr ⟨all, generates d _ ?_ ?_⟩
  · intro q x
    have contains : (↑(f q) : Set (Fix a (d.point q))) ⊆
        (Subgroup.closure (↑all : Set G)).comap (Fix a (d.point q)).subtype := by
      intro y hy
      apply Subgroup.subset_closure
      exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
        ⟨q, Finset.mem_univ _, Finset.mem_image.mpr ⟨y, hy, rfl⟩⟩)
    have le := (Subgroup.closure_le _).mpr contains
    rw [hf q] at le
    exact le (Subgroup.mem_top x)
  · intro e _
    apply Subgroup.subset_closure
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e, Finset.mem_univ _, rfl⟩)

end WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies

#print axioms WellNestedWordProblem.GraphPair.Whitehead.BoundaryCut.orbitFibers
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies.fg_of_finite_quotient
