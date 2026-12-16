import WellNestedWordProblem.RelativeSurfaceMaps.RetainedForest

/-! Retained peripheral lifts in the sheet forest. On each component
the peripheral map is injective and keeps its original stabilizers. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies
namespace Peripherals

set_option autoImplicit false

open Function WellNestedWordProblem.GraphPair.Whitehead.BoundaryCut

noncomputable section

variable {G X P Ω : Type} [Group G] [MulAction G X] [MulAction G P] [MulAction G Ω]

variable (site : P → X) (site_move : ∀ (g : G) p, site (g • p) = g • site p)

include site_move in
def locatedOrbit : MulAction.orbitRel.Quotient G P → MulAction.orbitRel.Quotient G X :=
  Quotient.map site (by
    intro x y h
    obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp h)
    exact MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr ⟨g, (site_move g y).symm⟩))

variable (frame : X → Equiv.Perm Ω)
variable (move : ∀ (g : G) (v : X) (s : Ω), g • frame v s = frame (g • v) s)
variable (keep : MulAction.orbitRel.Quotient G X → Set Ω)

include site_move move in
theorem marked_frame_move (g : G) (p : P) (s : Ω) :
    g • (frame ∘ site) p s = (frame ∘ site) (g • p) s := by
  change g • frame (site p) s = frame (site (g • p)) s
  rw [site_move, move]

/-- A peripheral lift is retained when its marked vertex is retained. -/
abbrev Lift (site : P → X) (site_move : ∀ (g : G) p, site (g • p) = g • site p)
    (frame : X → Equiv.Perm Ω) (keep : MulAction.orbitRel.Quotient G X → Set Ω) : Type :=
  retained (G := G) (frame ∘ site) (keep ∘ locatedOrbit site site_move)

@[instance_reducible] def markedAction (site : P → X)
    (site_move : ∀ (g : G) p, site (g • p) = g • site p) (frame : X → Equiv.Perm Ω)
    (move : ∀ (g : G) (v : X) (s : Ω), g • frame v s = frame (g • v) s)
    (keep : MulAction.orbitRel.Quotient G X → Set Ω) : MulAction G (Lift (G := G) site site_move frame keep) :=
  retainedAction (frame ∘ site) (marked_frame_move site site_move frame move)
    (keep ∘ locatedOrbit site site_move)

def liftedPeripheralSite (site : P → X) (site_move : ∀ (g : G) p, site (g • p) = g • site p)
    (frame : X → Equiv.Perm Ω) (keep : MulAction.orbitRel.Quotient G X → Set Ω) (p : Lift (G := G) site site_move frame keep) : retained (G := G) frame keep := by
  refine ⟨(p.val.1, site p.val.2), ?_⟩
  exact p.property

theorem lifted_site_move (g : G) (p : Lift (G := G) site site_move frame keep) :
    letI := retainedAction frame move keep
    letI := markedAction site site_move frame move keep
    liftedPeripheralSite site site_move frame keep (g • p) = g • liftedPeripheralSite site site_move frame keep p :=
  Subtype.ext (Prod.ext rfl (site_move g p.val.2))

/-- If a given peripheral orbit is attached at a vertex having (k)
copies, it has (k) lifts in the copied system. The family of copies
is indexed by the original peripheral orbits. -/
def peripheralLiftOrbits (C : MulAction.orbitRel.Quotient G X → Type) (mark : ∀ q, C q → Ω)
    (injective : ∀ q, Injective (mark q)) :
    letI := markedAction site site_move frame move (fun q => Set.range (mark q))
    (Σ q : MulAction.orbitRel.Quotient G P, C (locatedOrbit site site_move q)) ≃
      MulAction.orbitRel.Quotient G (Lift (G := G) site site_move frame (fun q => Set.range (mark q))) :=
  retainedVertexOrbits (frame ∘ site) (marked_frame_move site site_move frame move)
    (C ∘ locatedOrbit site site_move) (fun q => mark (locatedOrbit site site_move q))
    (fun q => injective (locatedOrbit site site_move q))

variable (F : Ω → SimpleGraph X)
local notation "D" => retainedGraph (G := G) frame keep F
variable (edgeMove : ∀ (g : G) (s : Ω) {x y : X}, (F s).Adj x y → (F (g • s)).Adj (g • x) (g • y))

def componentOf (p : Lift (G := G) site site_move frame keep) : (D).ConnectedComponent :=
  (D).connectedComponentMk (liftedPeripheralSite site site_move frame keep p)

theorem componentOf_move (g : G) (p : Lift (G := G) site site_move frame keep) :
    letI := retainedAction frame move keep
    letI := partAction D (preserves_retained frame move keep F edgeMove)
    letI := markedAction site site_move frame move keep
    componentOf site site_move frame keep F (g • p) = g • componentOf site site_move frame keep F p := by
  letI := retainedAction frame move keep
  letI := partAction D (preserves_retained frame move keep F edgeMove)
  letI := markedAction site site_move frame move keep
  change (D).connectedComponentMk (liftedPeripheralSite site site_move frame keep (g • p)) = _
  rw [lifted_site_move site site_move frame move keep]
  exact vertex_moves D (preserves_retained frame move keep F edgeMove) g _

abbrev InComponent (c : (D).ConnectedComponent) := Fiber (componentOf site site_move frame keep F) c

@[instance_reducible] def inComponentAction (c : (D).ConnectedComponent) :
    letI := retainedAction frame move keep
    letI := partAction D (preserves_retained frame move keep F edgeMove)
    MulAction (MulAction.stabilizer G c) (InComponent site site_move frame keep F c) :=
  letI := retainedAction frame move keep
  letI := partAction D (preserves_retained frame move keep F edgeMove)
  letI := markedAction site site_move frame move keep
  fiberAction _ (componentOf_move site site_move frame move keep F edgeMove) c

abbrev forget (c : (D).ConnectedComponent) (p : InComponent site site_move frame keep F c) : P :=
  p.val.val.2

theorem forget_injective (c : (D).ConnectedComponent) :
    Injective (forget site site_move frame keep F c) := by
  intro x y same
  have path : (D).Reachable (liftedPeripheralSite site site_move frame keep x.val)
      (liftedPeripheralSite site site_move frame keep y.val) :=
    SimpleGraph.ConnectedComponent.exact (x.property.trans y.property.symm)
  exact Subtype.ext (Subtype.ext (Prod.ext (retained_reachable_on_sheet frame keep F path) same))

set_option maxHeartbeats 1350000 in
/-- The peripheral map of a component is equivariant, injective, and
each peripheral stabilizer maps onto the corresponding stabilizer in
the original action. These are the group-action conditions used for
essentiality in the copied graph of spaces. -/
theorem component_peripherals (c : (D).ConnectedComponent)
    (fix : ∀ (x : X) (g : G), g • x = x → ∀ s : Ω, g • s = s) :
    letI := retainedAction frame move keep
    letI := partAction D (preserves_retained frame move keep F edgeMove)
    let K := MulAction.stabilizer G c
    letI := inComponentAction site site_move frame move keep F edgeMove c
    Injective (forget site site_move frame keep F c) ∧
      (∀ (g : K) (p : InComponent site site_move frame keep F c),
        forget site site_move frame keep F c (g • p) = (g : G) • forget site site_move frame keep F c p) ∧
      ∀ p : InComponent site site_move frame keep F c,
        (MulAction.stabilizer K p).map K.subtype =
          MulAction.stabilizer G (forget site site_move frame keep F c p) := by
  letI := retainedAction frame move keep
  letI := partAction D (preserves_retained frame move keep F edgeMove)
  letI := markedAction site site_move frame move keep
  let K := MulAction.stabilizer G c
  letI := inComponentAction site site_move frame move keep F edgeMove c
  refine ⟨forget_injective site site_move frame keep F c, fun _ _ => rfl, fun p => ?_⟩
  ext g
  constructor
  · rintro ⟨h, hp, rfl⟩
    exact congrArg (forget site site_move frame keep F c) (show h • p = p from hp)
  · intro hp
    change g • p.val.val.2 = p.val.val.2 at hp
    have site_eq : g • site p.val.val.2 = site p.val.val.2 := by
      rw [← site_move, hp]
    have fixed : g • p.val = p.val := Subtype.ext (Prod.ext (fix _ g site_eq _) hp)
    have inK : g ∈ K := by
      change g • c = c
      calc
        g • c = g • componentOf site site_move frame keep F p.val :=
          congrArg (g • ·) p.property.symm
        _ = componentOf site site_move frame keep F (g • p.val) :=
          (componentOf_move site site_move frame move keep F edgeMove g p.val).symm
        _ = componentOf site site_move frame keep F p.val :=
          congrArg (componentOf site site_move frame keep F) fixed
        _ = c := p.property
    exact ⟨⟨g, inK⟩, Subtype.ext fixed, rfl⟩

end

end Peripherals
end WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies.Peripherals.peripheralLiftOrbits
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies.Peripherals.component_peripherals
