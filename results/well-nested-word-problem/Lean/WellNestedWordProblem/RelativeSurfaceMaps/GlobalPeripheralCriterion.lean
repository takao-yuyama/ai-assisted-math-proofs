import WNGraphPairActualTreeCriterion
import WellNestedWordProblem.RelativeSurfaceMaps.ComponentOrbits
import WellNestedWordProblem.RelativeSurfaceMaps.PhysicalForest

/-! Use the relative free-splitting criterion with peripheral flags given
globally as a group set over the original tree. Its marked words can be
indexed by the orbits of these flags. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies

open Function MullerSchupp.GroupTree MullerSchupp.GroupTreeSubdivision WellNestedWordProblem.BassSerre WNPlane.FreeFactors
open WellNestedWordProblem.GraphPair.Whitehead.BoundaryCut
attribute [local instance] WNPlane.projectInstance

noncomputable section

variable {G V Q : Type} [Group G] [MulAction G Q] {t : Rooted V}
variable (a : Action G V t)
variable (site : Q → V) (move : ∀ (g : G) (p : Q), site (g • p) = a.act g (site p))

abbrev VertexPeripherals (v : V) := {p : Q // site p = v}

@[instance_reducible] def vertexPeripheralAction (v : V) :
    MulAction (Fix a v) (VertexPeripherals site v) :=
  letI := vertexMulAction a
  fiberAction site move v

theorem vertex_peripheral_stabilizer (v : V) (p : VertexPeripherals site v) :
    letI := vertexPeripheralAction a site move v
    (MulAction.stabilizer (Fix a v) p).map (Fix a v).subtype = MulAction.stabilizer G p.val := by
  letI := vertexPeripheralAction a site move v
  ext g
  constructor
  · rintro ⟨x, fix, rfl⟩
    exact congrArg Subtype.val (show x • p = p from fix)
  · intro fixe
    have hit : g • p.val = p.val := fixe
    have belongs : a.act g v = v := by
      calc
        a.act g v = a.act g (site p.val) := congrArg (a.act g) p.property.symm
        _ = site (g • p.val) := (move g p.val).symm
        _ = v := (congrArg site hit).trans p.property
    exact ⟨⟨g, belongs⟩, Subtype.ext hit, rfl⟩

theorem vertex_peripheral_finite [Finite (MulAction.orbitRel.Quotient G Q)] (v : V) :
    letI := vertexPeripheralAction a site move v
    Finite (MulAction.orbitRel.Quotient (Fix a v) (VertexPeripherals site v)) := by
  let _ := vertexMulAction a
  let _ := vertexPeripheralAction a site move v
  obtain ⟨inject⟩ := fiber_orbits_inject site move v
  exact Finite.of_injective inject inject.injective

set_option maxHeartbeats 1900000 in
/-- Local relative indecomposability of the tree vertices prevents a
free splitting relative to the chosen generators of the peripheral
orbit representatives. -/
theorem global_peripheral_indecomposable {B : Type} [Finite B]
    [Finite (MulAction.orbitRel.Quotient G Q)] (basis : G ≃* FreeGroup B)
    (no : NoInversion a) (finite : FiniteEdgeOrbits a) (e₀ : Upper t)
    (z : Upper t → G) (edge : ∀ e, Fix a e.val ⊓ Fix a (t.parent e.val) = Subgroup.zpowers (z e))
    (infinite : ∀ e, ¬ IsOfFinOrder (z e))
    (rim : MulAction.orbitRel.Quotient G Q → G)
    (spans : ∀ j, MulAction.stabilizer G j.out = Subgroup.zpowers (rim j))
    (live : ∀ j, ¬ IsOfFinOrder (rim j))
    (non : ∀ v, Nonempty (VertexStar t (VertexPeripherals site) v))
    (local_ : letI := vertexPeripheralAction a site move; ∀ v, LocalIrreducible a (VertexPeripherals site) v)
    {L R : Type} [Group L] [Group R] [Nontrivial L] [Nontrivial R] (e : G ≃* Monoid.Coprod L R) :
    ¬ ∀ j, ∃ k : Monoid.Coprod L R, k⁻¹ * e (rim j) * k ∈ Monoid.Coprod.inl.range ∨
      k⁻¹ * e (rim j) * k ∈ Monoid.Coprod.inr.range := by
  let _ := vertexPeripheralAction a site move
  let name (p : Q) : MulAction.orbitRel.Quotient G Q := ⟦p⟧
  have travels (p : Q) : ∃ g : G, g • (name p).out = p :=
    MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp (Quotient.exact (name p).out_eq.symm))
  choose turn hits using travels
  let label (p : Q) := MulAut.conj (turn p) (rim (name p))
  have cyclic (p : Q) : MulAction.stabilizer G p = Subgroup.zpowers (label p) := by
    calc
      MulAction.stabilizer G p = MulAction.stabilizer G (turn p • (name p).out) :=
        congrArg (MulAction.stabilizer G) (hits p).symm
      _ = _ := by rw [MulAction.stabilizer_smul_eq_stabilizer_map_conj, spans, MonoidHom.map_zpowers]; rfl
  have infi (p : Q) : ¬ IsOfFinOrder (label p) := by
    intro eq
    exact live (name p) ((show Injective (MulAut.conj (turn p)).toMonoidHom from
      (MulAut.conj (turn p)).injective).isOfFinOrder_iff.mp eq)
  let p (v : V) (u : VertexPeripherals site v) := label u.val
  have impossible := actual_tree_indecomposable_of_basis a (VertexPeripherals site) p basis z no finite
    e₀ edge infinite (fun v u => (vertex_peripheral_stabilizer a site move v u).trans (cyclic u.val))
    (fun _ u => infi u.val) (vertex_peripheral_finite a site move) non local_ e
  intro elliptic
  apply impossible
  intro v u
  obtain ⟨k, side⟩ := elliptic (name u.val)
  let g := turn u.val
  refine ⟨e g * k, ?_⟩
  have same : (e g * k)⁻¹ * e (p v u) * (e g * k) = k⁻¹ * e (rim (name u.val)) * k := by
    dsimp only [p, label, MulAut.conj_apply]
    change (e g * k)⁻¹ * e (g * rim (name u.val) * g⁻¹) * (e g * k) = _
    simp only [map_mul, map_inv]
    group
  rwa [same]

end

end WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies.vertex_peripheral_stabilizer
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies.global_peripheral_indecomposable
