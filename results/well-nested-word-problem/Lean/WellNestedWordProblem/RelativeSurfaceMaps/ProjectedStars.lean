import WellNestedWordProblem.RelativeSurfaceMaps.ComponentStars
import WellNestedWordProblem.RelativeSurfaceMaps.ComponentIrreducible

/-! A star in the retained component has the same flags, action and
vertex stabilizer as its projected star in the original tree. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies

open Function MullerSchupp.GroupTree MullerSchupp.GroupTreeSubdivision WellNestedWordProblem.BassSerre WNPlane.FreeFactors
open WellNestedWordProblem.GraphPair.Whitehead.BoundaryCut
attribute [local instance] WNPlane.projectInstance

noncomputable section

private def otherEnd {V : Type} (t : Rooted V) (v : V) (e : Upper t) : V := by
  classical
  exact if e.val = v then t.parent e.val else e.val

private theorem other_endpoints {V : Type} (t : Rooted V) (v : V)
    (e : {e : Upper t // incident t e v}) : Ends t e.val v (otherEnd t v e.val) := by
  classical
  by_cases eq : e.val.val = v
  · exact Or.inl ⟨eq, by rw [otherEnd, ite_eq_left eq]⟩
  · exact Or.inr ⟨by rw [otherEnd, ite_eq_right eq], e.property.resolve_left eq⟩

private theorem other_end_of_ends {V : Type} (t : Rooted V) (v w : V)
    (e : Upper t) (h : Ends t e v w) : otherEnd t v e = w := by
  rcases h with ⟨left, right⟩ | ⟨left, right⟩
  · rw [otherEnd, ite_eq_left left, right]
  · have ne : e.val ≠ v := by
      intro eq
      have impossible := t.lower e.val e.property
      have same : t.parent e.val = e.val := right.trans eq.symm
      rw [same] at impossible
      omega
    rw [otherEnd, ite_eq_right ne, left]

private def flagNeighbors {V : Type} (t : Rooted V) (v : V) :
    {e : Upper t // incident t e v} ≃ {w : V // t.Adj v w} := by
  let φ (e : {e : Upper t // incident t e v}) : {w : V // t.Adj v w} :=
    ⟨otherEnd t v e.val, by
      obtain ⟨l, r⟩ | ⟨l, r⟩ := other_endpoints t v e
      · exact Or.inl ⟨fun eq => e.val.property (l.trans eq), (congrArg t.parent l).symm.trans r⟩
      · exact Or.inr ⟨fun eq => e.val.property (l.trans eq), (congrArg t.parent l).symm.trans r⟩⟩
  refine Equiv.ofBijective φ ⟨?_, ?_⟩
  · intro e f same
    have eq : otherEnd t v e.val = otherEnd t v f.val := congrArg Subtype.val same
    apply Subtype.ext
    have ends : Ends t e.val v (otherEnd t v f.val) := by
      rw [← eq]
      exact other_endpoints t v e
    exact ends_unique t ends (other_endpoints t v f)
  · intro w
    obtain ⟨f, hit⟩ := endpoints t w.property
    have there : incident t f v := hit.elim (fun h => Or.inl h.1) (fun h => Or.inr h.2)
    exact ⟨⟨f, there⟩, Subtype.ext (other_end_of_ends t v w.val f hit)⟩

private theorem flag_neighbor_move {G V : Type} [Group G] {t : Rooted V}
    (a : Action G V t) (v : V) (g : Fix a v) (e : {e : Upper t // incident t e v}) :
    letI := flagAction a v
    (flagNeighbors t v (g • e)).val = a.act g (flagNeighbors t v e).val := by
  let _ := flagAction a v
  have moved := move_ends a (g : G) (other_endpoints t v e)
  change Ends t (moveEdge a (g : G) e.val) (a.act g v) (a.act g (otherEnd t v e.val)) at moved
  rw [show a.act g v = v from g.property] at moved
  exact other_end_of_ends t v _ _ moved

/-- Transfer relative indecomposability along an equivariant bijection
of flag sets and an isomorphism of the acting groups. -/
theorem indecomposable_flags_of_equiv {H K U W : Type} [Group H] [Group K]
    [MulAction H U] [MulAction K W] (group : H ≃* K) (flags : U ≃ W)
    (moves : ∀ (h : H) (u : U), flags (h • u) = group h • flags u)
    (irred : IndecomposableFlags K (id : W → W)) : IndecomposableFlags H (id : U → U) := by
  intro L R gl gr nl nr split elliptic
  apply irred L R (group.symm.trans split)
  intro f
  obtain ⟨k, side⟩ := elliptic (flags.symm f)
  have hits (x : K) (hx : x ∈ MulAction.stabilizer K f) :
      group.symm x ∈ MulAction.stabilizer H (flags.symm f) := by
    change group.symm x • flags.symm f = flags.symm f
    apply flags.injective
    rw [moves, group.apply_symm_apply, flags.apply_symm_apply]
    exact hx
  exact ⟨k, side.imp (fun h x hx => h _ (hits x hx)) (fun h x hx => h _ (hits x hx))⟩


/-- For a vertex with no marked peripheral flags, the neighboring
vertices detect relative indecomposability of the edge star. -/
theorem local_irreducible_from_neighbors {G V : Type} [Group G] {t : Rooted V}
    (a : Action G V t) (P : V → Type) [∀ x, MulAction (Fix a x) (P x)] (v : V) [IsEmpty (P v)]
    [MulAction (Fix a v) {y : V // t.Adj v y}]
    (moves : ∀ (g : Fix a v) (y : {y : V // t.Adj v y}), (g • y).val = a.act g y.val)
    (basis : ∃ (E : Type) (_ : Fintype E) (_ : Nontrivial E), Nonempty (Fix a v ≃* FreeGroup E))
    (irred : IndecomposableFlags (Fix a v) (id : {y : V // t.Adj v y} → _)) :
    LocalIrreducible a P v := by
  let _ := flagAction a v
  let _ := localAction a P v
  let f : VertexStar t P v ≃ {y : V // t.Adj v y} :=
    (Equiv.sumEmpty _ _).trans (flagNeighbors t v)
  have equivariant (g : Fix a v) (u : VertexStar t P v) :
      f (g • u) = (MulEquiv.refl (Fix a v)) g • f u := by
    cases u with
    | inl e =>
      exact Subtype.ext ((flag_neighbor_move a v g e).trans
        (moves g (flagNeighbors t v e)).symm)
    | inr p => exact isEmptyElim p
  exact Or.inr ⟨basis, indecomposable_flags_of_equiv (MulEquiv.refl _) f equivariant irred⟩

namespace Placement

variable {G V P : Type} [Group G] [MulAction G P] {t : Rooted V}
variable {a : Action G V t} {d : Domain a} {M : PartialMatching d} (B : Placement M) (c : B.Components)
variable (site : P → V) (move : ∀ (g : G) (p : P), site (g • p) = a.act g (site p))

abbrev RetainedNeighbors (v : c) := {w : V // (B.lifted v.val.val.1).Adj (B.baseVertex c v) w}

@[instance_reducible] def retainedNeighborAction (v : c) :
    MulAction (Fix a (B.baseVertex c v)) (B.RetainedNeighbors c v) where
  smul g w := ⟨a.act g w.val, by
    have fixed : a.act g (B.baseVertex c v) = B.baseVertex c v := g.property
    have sheet : B.action g v.val.val.1 = v.val.val.1 := B.sheet_fixed _ _ fixed _
    simpa only [fixed, sheet] using B.lifted_move (g : G) v.val.val.1 w.property⟩
  one_smul w := Subtype.ext (a.unit w.val)
  mul_smul g h w := Subtype.ext (a.mul g h w.val)

def neighborProjection (v : c) : {w : c // (B.componentTree c).Adj v w} ≃ B.RetainedNeighbors c v :=
  Equiv.ofBijective (fun w => ⟨B.baseVertex c w.val, ((B.component_adj c _ _).mp w.property).2⟩) ⟨
    fun _ _ eq => Subtype.ext (B.componentHom_injective c (congrArg Subtype.val eq)),
    fun w => by
      obtain ⟨v', edge, hit⟩ := B.component_lifted_neighbor c v w.property
      exact ⟨⟨v', edge⟩, Subtype.ext hit⟩⟩

def peripheralProjection (v : c) :
    VertexPeripherals (B.componentPeripheralSite site move c) v ≃ VertexPeripherals site (B.baseVertex c v) := by
  letI := vertexMulAction a
  letI := B.sheetAction
  let read (p : VertexPeripherals (B.componentPeripheralSite site move c) v) :
      VertexPeripherals site (B.baseVertex c v) :=
    ⟨B.peripheralFlag site move c p.val, congrArg (B.baseVertex c) p.property⟩
  apply Equiv.ofBijective read
  constructor
  · intro p q eq
    exact Subtype.ext (Peripherals.forget_injective site move B.frame B.keep B.lifted c (congrArg Subtype.val eq))
  · intro p
    have keep : (v.val.val.1, site p.val) ∈ retained (G := G) B.frame B.keep := by
      rw [p.property]
      exact v.val.property
    let lift : B.PeripheralLift site move := ⟨(v.val.val.1, p.val), keep⟩
    have same : Peripherals.liftedPeripheralSite site move B.frame B.keep lift = v.val :=
      Subtype.ext (Prod.ext rfl p.property)
    let marked : B.ComponentPeripheral site move c :=
      ⟨lift, (congrArg B.forest.connectedComponentMk same).trans v.property⟩
    exact ⟨⟨marked, Subtype.ext same⟩, Subtype.ext rfl⟩

abbrev ProjectedStar (v : c) := B.RetainedNeighbors c v ⊕ VertexPeripherals site (B.baseVertex c v)

@[instance_reducible] def projectedStarAction (v : c) : MulAction (Fix a (B.baseVertex c v))
    (B.ProjectedStar c site v) :=
  letI := B.retainedNeighborAction c v
  letI := vertexPeripheralAction a site move (B.baseVertex c v)
  inferInstanceAs (MulAction (Fix a (B.baseVertex c v))
    (B.RetainedNeighbors c v ⊕ VertexPeripherals site (B.baseVertex c v)))

def starProjection (v : c) :
    VertexStar (B.componentTree c) (VertexPeripherals (B.componentPeripheralSite site move c)) v ≃
      B.ProjectedStar c site v :=
  Equiv.sumCongr ((flagNeighbors (B.componentTree c) v).trans (B.neighborProjection c v))
    (B.peripheralProjection c site move v)

theorem star_projection_move (v : c) (g : Fix (B.componentTreeAction c) v)
    (u : VertexStar (B.componentTree c) (VertexPeripherals (B.componentPeripheralSite site move c)) v) :
    letI := B.componentPeripheralAction site move c
    letI := vertexPeripheralAction (B.componentTreeAction c) (B.componentPeripheralSite site move c)
      (B.component_peripheral_site_move site move c)
    letI := localAction (B.componentTreeAction c) (VertexPeripherals (B.componentPeripheralSite site move c)) v
    letI := B.projectedStarAction c site move v
    B.starProjection c site move v (g • u) =
      B.componentVertexGroup c v g • B.starProjection c site move v u := by
  let _ := B.componentPeripheralAction site move c
  let _ := vertexPeripheralAction (B.componentTreeAction c) (B.componentPeripheralSite site move c)
    (B.component_peripheral_site_move site move c)
  let _ := localAction (B.componentTreeAction c) (VertexPeripherals (B.componentPeripheralSite site move c)) v
  let _ := B.projectedStarAction c site move v
  cases u with
  | inl e =>
    let _ := flagAction (B.componentTreeAction c) v
    have moved := flag_neighbor_move (B.componentTreeAction c) v g e
    exact congrArg Sum.inl (Subtype.ext (congrArg (B.baseVertex c) moved))
  | inr p => rfl

def ProjectedIrreducible (v : c) : Prop :=
  letI := B.projectedStarAction c site move v
  (IsCyclic (Fix a (B.baseVertex c v)) ∧ Nontrivial (B.ProjectedStar c site v)) ∨
    (∃ (E : Type) (_ : Fintype E) (_ : Nontrivial E),
      Nonempty (Fix a (B.baseVertex c v) ≃* FreeGroup E)) ∧
    IndecomposableFlags (Fix a (B.baseVertex c v)) (id : B.ProjectedStar c site v → _)

set_option maxHeartbeats 1500000 in
/-- Relative indecomposability of the projected star and the
two-flag condition for a cyclic star pass to the actual component. -/
theorem local_irreducible_of_projection (v : c) (model : B.ProjectedIrreducible c site move v) :
    letI := B.componentPeripheralAction site move c
    letI := vertexPeripheralAction (B.componentTreeAction c) (B.componentPeripheralSite site move c)
      (B.component_peripheral_site_move site move c)
    LocalIrreducible (B.componentTreeAction c) (VertexPeripherals (B.componentPeripheralSite site move c)) v := by
  let _ := B.componentPeripheralAction site move c
  let _ := vertexPeripheralAction (B.componentTreeAction c) (B.componentPeripheralSite site move c)
    (B.component_peripheral_site_move site move c)
  let _ := localAction (B.componentTreeAction c) (VertexPeripherals (B.componentPeripheralSite site move c)) v
  let _ := B.projectedStarAction c site move v
  let f := B.componentVertexGroup c v
  let g := B.starProjection c site move v
  rcases model with ⟨cyclic, two⟩ | ⟨⟨E, finite, many, ⟨basis⟩⟩, irred⟩
  · let _ := cyclic
    let _ := two
    exact Or.inl ⟨isCyclic_of_surjective f.symm f.symm.surjective, g.symm.injective.nontrivial⟩
  · exact Or.inr ⟨⟨E, finite, many, ⟨f.trans basis⟩⟩,
      indecomposable_flags_of_equiv f g (B.star_projection_move c site move v) irred⟩


set_option maxHeartbeats 1000000 in
/-- If a copy contains every neighbor of its original vertex, its
projected star inherits local irreducibility from the original star. -/
theorem projected_irreducible_of_full_neighbors (v : c)
    (full : ∀ y, t.Adj (B.baseVertex c v) y → (B.lifted v.val.val.1).Adj (B.baseVertex c v) y)
    (original : letI := vertexPeripheralAction a site move
      LocalIrreducible a (VertexPeripherals site) (B.baseVertex c v)) :
    B.ProjectedIrreducible c site move v := by
  let x := B.baseVertex c v
  let H := Fix a x
  let _ := vertexPeripheralAction a site move
  let _ := flagAction a x
  let _ := localAction a (VertexPeripherals site) x
  let _ := B.retainedNeighborAction c v
  let _ := B.projectedStarAction c site move v
  let φ : B.RetainedNeighbors c v ≃ {y : V // t.Adj x y} :=
    Equiv.subtypeEquivRight (fun y => ⟨fun h => B.lifted_le v.val.val.1 h, full y⟩)
  let e := flagNeighbors t x
  let f : B.ProjectedStar c site v ≃ VertexStar t (VertexPeripherals site) x :=
    Equiv.sumCongr (φ.trans e.symm) (Equiv.refl _)
  have moves (h : H) (s : B.ProjectedStar c site v) : f (h • s) = (MulEquiv.refl H) h • f s := by
    cases s with
    | inl y =>
      change Sum.inl (e.symm (φ (h • y))) = Sum.inl (h • e.symm (φ y))
      apply congrArg Sum.inl
      apply e.injective
      rw [e.apply_symm_apply]
      apply Subtype.ext
      have hit := flag_neighbor_move a x h (e.symm (φ y))
      change (e (h • e.symm (φ y))).val = a.act h (e (e.symm (φ y))).val at hit
      rw [e.apply_symm_apply] at hit
      exact hit.symm
    | inr p => rfl
  rcases original with ⟨cyclic, two⟩ | ⟨basis, irred⟩
  · let _ := two
    exact Or.inl ⟨cyclic, f.symm.injective.nontrivial⟩
  · exact Or.inr ⟨basis, indecomposable_flags_of_equiv (MulEquiv.refl H) f moves irred⟩

end Placement

end

end WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies.Placement.star_projection_move
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies.Placement.local_irreducible_of_projection

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies.Placement.projected_irreducible_of_full_neighbors

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies.local_irreducible_from_neighbors
