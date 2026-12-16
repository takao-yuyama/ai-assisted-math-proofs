import WellNestedWordProblem.RelativeSurfaceMaps.PhysicalForest

/-! Restrict the sheet forest to the copies specified by a partial
matching. This removes unused vertices of the completed finite cover
while preserving the stabilizers of the retained vertices. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies

open Function WellNestedWordProblem.GraphPair.Whitehead.BoundaryCut

noncomputable section

variable {G X Ω : Type} [Group G] [MulAction G X] [MulAction G Ω]

local notation "Orbit" => MulAction.orbitRel.Quotient G

private theorem orbit_mk_smul {Y : Type} [MulAction G Y] (g : G) (x : Y) :
    (⟦g • x⟧ : Orbit Y) = ⟦x⟧ :=
  Quotient.sound (MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr ⟨g, rfl⟩))

/-- The prescribed copies as a subset of a finite permutation cover.
Its first coordinate is a sheet in the permutation action, and the
second coordinate is a vertex of the original tree. -/
def retained (frame : X → Equiv.Perm Ω) (keep : Orbit X → Set Ω) : Set (Ω × X) :=
  {p | (frame p.2).symm p.1 ∈ keep ⟦p.2⟧}

variable (frame : X → Equiv.Perm Ω)
variable (move : ∀ (g : G) (x : X) (s : Ω), g • frame x s = frame (g • x) s)
variable (keep : MulAction.orbitRel.Quotient G X → Set Ω)

include move in
theorem retained_smul (g : G) {z : Ω × X} (hz : z ∈ retained (G := G) frame keep) :
    g • z ∈ retained (G := G) frame keep := by
  change (frame (g • z.2)).symm (g • z.1) ∈ keep (Quotient.mk (MulAction.orbitRel G X) (g • z.2))
  have same := raw_move frame move g z
  change (frame (g • z.2)).symm (g • z.1) = (frame z.2).symm z.1 at same
  rw [same, orbit_mk_smul]
  exact hz

@[instance_reducible] def retainedAction : MulAction G (retained (G := G) frame keep) where
  smul g z := ⟨g • z.val, retained_smul frame move keep g z.property⟩
  one_smul z := Subtype.ext (one_smul G z.val)
  mul_smul g h z := Subtype.ext (mul_smul g h z.val)

set_option maxHeartbeats 850000 in
/-- The retained vertices have exactly one orbit per specified copy. -/
def retainedVertexOrbits (C : Orbit X → Type) (mark : ∀ q, C q → Ω)
    (injective : ∀ q, Injective (mark q)) :
    letI := retainedAction frame move (fun q => Set.range (mark q))
    (Σ q, C q) ≃ Orbit (retained (G := G) frame (fun q => Set.range (mark q))) := by
  let S := retained (G := G) frame (fun q => Set.range (mark q))
  letI := retainedAction frame move (fun q => Set.range (mark q))
  let coord := liftedOrbitCoordinates frame move
  let O := {o : Orbit (Ω × X) // (coord o).1 ∈ Set.range (mark (coord o).2)}
  let descend : Orbit S → O := Quotient.lift
    (fun z : S => ⟨⟦z.val⟧, z.property⟩) (by
      intro x y related
      obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp related)
      have eq := congrArg (fun v : Ω × X => (⟦v⟧ : Orbit (Ω × X))) (congrArg Subtype.val hg)
      exact Subtype.ext (eq.symm.trans (orbit_mk_smul g y.val)))
  have exactOrbit : Bijective descend := by
    constructor
    · intro u v
      induction u using Quotient.inductionOn with
      | _ x =>
        induction v using Quotient.inductionOn with
        | _ y =>
          intro same
          have same' : (⟦x.val⟧ : Orbit (Ω × X)) = ⟦y.val⟧ := congrArg Subtype.val same
          obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp (Quotient.exact same'))
          exact Quotient.sound (MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr ⟨g, Subtype.ext hg⟩))
    · rintro ⟨o, ho⟩
      obtain ⟨v, rfl⟩ := Quotient.exists_rep o
      exact ⟨⟦⟨v, ho⟩⟧, rfl⟩
  exact (activeOrbits frame move C mark injective).trans (Equiv.ofBijective descend exactOrbit).symm

variable (F : Ω → SimpleGraph X)

/-- Only the marked copies are vertices. Edges are precisely the
selected sheet edges between those copies. -/
abbrev retainedGraph : SimpleGraph (retained (G := G) frame keep) :=
  (sheetGraph F).comap Subtype.val

include move in
theorem preserves_retained
    (edgeMove : ∀ (g : G) (s : Ω) {x y : X}, (F s).Adj x y → (F (g • s)).Adj (g • x) (g • y)) :
    letI := retainedAction frame move keep
    WNPlane.TreeAction.Preserves G (retainedGraph (G := G) frame keep F) := by
  let _ := retainedAction frame move keep
  intro g u v h
  exact preserves_sheets F edgeMove g h

omit [MulAction G Ω] in
theorem retained_reachable_on_sheet {x y : retained (G := G) frame keep}
    (h : (retainedGraph (G := G) frame keep F).Reachable x y) : x.val.1 = y.val.1 := by
  let f : retainedGraph (G := G) frame keep F →g sheetGraph F :=
    ⟨Subtype.val, fun {_ _} h => h⟩
  exact stays_on_sheet F (h.map f)

set_option maxHeartbeats 1000000 in
/-- A component of the retained graph embeds in its original tree.
Its component stabilizer acts cocompactly when the retained graph has
finitely many vertex orbits, and has the full original vertex groups. -/
theorem retained_component_groups (T : SimpleGraph X) (tree : T.IsTree) (sub : ∀ s, F s ≤ T)
    (edgeMove : ∀ (g : G) (s : Ω) {x y : X}, (F s).Adj x y → (F (g • s)).Adj (g • x) (g • y))
    (fix : ∀ (x : X) (g : G), g • x = x → ∀ s : Ω, g • s = s)
    (finite : letI := retainedAction frame move keep; Finite (Orbit (retained (G := G) frame keep)))
    (c : (retainedGraph (G := G) frame keep F).ConnectedComponent) :
    letI := retainedAction frame move keep
    let D := retainedGraph (G := G) frame keep F
    letI := partAction D (preserves_retained (G := G) frame move keep F edgeMove)
    c.toSimpleGraph.IsTree ∧
      let K := MulAction.stabilizer G c
      ∃ inst : MulAction K c, let _ := inst
        Finite (MulAction.orbitRel.Quotient K c) ∧
        WNPlane.TreeAction.Preserves K c.toSimpleGraph ∧
        (∀ v : c, (MulAction.stabilizer K v).map K.subtype = MulAction.stabilizer G v.val.val.2) ∧
        ∀ v : c, K ≤ MulAction.stabilizer G v.val.val.1 := by
  let D := retainedGraph (G := G) frame keep F
  let _ := retainedAction frame move keep
  let pres := preserves_retained (G := G) frame move keep F edgeMove
  let _ := partAction D pres
  let _ := finite
  let f : c.toSimpleGraph →g T :=
    ⟨fun x => x.val.val.2, fun {u v} (h : (sheetGraph F).Adj u.val.val v.val.val) => sub _ h.2⟩
  have injective : Injective f := by
    intro x y eq
    have connected : D.Reachable x.val y.val := SimpleGraph.ConnectedComponent.exact
      (x.property.trans y.property.symm)
    exact Subtype.ext (Subtype.ext (Prod.ext (retained_reachable_on_sheet frame keep F connected) eq))
  have isTree : c.toSimpleGraph.IsTree :=
    ⟨c.connected_toSimpleGraph, tree.isAcyclic.comap f injective⟩
  obtain ⟨act, full, ⟨edge⟩, acts⟩ := full_vertex_groups D pres c
  refine ⟨isTree, act, Finite.of_injective edge edge.injective, acts, ?_, ?_⟩
  · intro v
    rw [full]
    ext g
    constructor
    · intro eq
      exact congrArg (fun x : retained (G := G) frame keep => x.val.2) (show g • v.val = v.val from eq)
    · intro eq
      change g • v.val = v.val
      exact Subtype.ext (Prod.ext (fix _ g eq _) eq)
  · intro v g hg
    have ht : D.Reachable (g • v.val) v.val := SimpleGraph.ConnectedComponent.exact (by
      rw [vertex_moves D pres, v.property, show g • c = c from hg])
    exact retained_reachable_on_sheet frame keep F ht

end

end WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies.retainedVertexOrbits
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies.retained_component_groups
