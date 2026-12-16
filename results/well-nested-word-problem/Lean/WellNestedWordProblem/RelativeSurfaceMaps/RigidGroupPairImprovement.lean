import WellNestedWordProblem.RelativeSurfaceMaps.ProjectedStars
import WellNestedWordProblem.RelativeSurfaceMaps.ReplacementEuler

/-! A rigid replacement with locally irreducible stars gives an
admissible essential family of free group pairs of strictly larger
normalized negative Euler characteristic. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.Relative

variable {I J G K E : Type} [Group G] [Group K] {target : I → G} {rim : J → K}

/-- Express the source group of a map of pairs in a chosen free basis. -/
def Hom.onBasis (f : Hom target rim) (basis : K ≃* FreeGroup E) : Hom target (basis ∘ rim) where
  hom := f.hom.comp basis.symm.toMonoidHom
  faithful := f.faithful.comp basis.symm.injective
  port := f.port
  degree := f.degree
  positive := f.positive
  sign := f.sign
  turn := f.turn
  reads j := by
    change f.hom (basis.symm (basis (rim j))) = _
    simpa only [basis.symm_apply_apply] using f.reads j
  essential i j x same hit := by
    obtain ⟨eq, mem⟩ := f.essential i j (basis.symm x) same hit
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp mem
    refine ⟨eq, Subgroup.mem_zpowers_iff.mpr ⟨n, ?_⟩⟩
    change basis (rim j) ^ n = x
    rw [← map_zpow, hn, basis.apply_symm_apply]

end WellNestedWordProblem.RelativeSurfaceMaps.Relative

namespace WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies

open Function MullerSchupp.GroupTree MullerSchupp.GroupTreeSubdivision WellNestedWordProblem.BassSerre WellNestedWordProblem.BassSerre.CyclicVertex WNPlane.FreeFactors
open WellNestedWordProblem.GraphPair.Whitehead WellNestedWordProblem.GraphPair.Whitehead.BoundaryCut
open WellNestedWordProblem.RelativeSurfaceMaps.Relative
open scoped BigOperators
attribute [local instance] WNPlane.projectInstance
attribute [local instance] Classical.propDecidable

noncomputable section

/-- An essential family into the original group pair, with a common
degree and strict improvement in negative Euler characteristic. -/
structure RigidCompetitor {I G : Type} [Group G] (target : I → G) (degree oldRank : ℕ) where
  Components : Type
  [finiteComponents : Fintype Components]
  Alphabet : Components → Type
  [finiteAlphabet : ∀ c, Fintype (Alphabet c)]
  [decidableAlphabet : ∀ c, DecidableEq (Alphabet c)]
  Boundary : Components → Type
  [finiteBoundary : ∀ c, Fintype (Boundary c)]
  rim : ∀ c, Boundary c → FreeGroup (Alphabet c)
  map : ∀ c, Hom target (rim c)
  irreducible : ∀ c, ¬ HasFreeSplitting (fun j => (rim c j).toWord)
  positive : 0 < degree
  degree_one : ∀ c j, (map c).degree j = 1
  uniform : ∀ i, Nat.card {p : Σ c, Boundary c // (map p.1).port p.2 = i} = degree
  improves : (degree : ℤ) * ((oldRank : ℤ) - 1) <
    ∑ c, ((Nat.card (Alphabet c) : ℤ) - 1)

attribute [instance] RigidCompetitor.finiteComponents RigidCompetitor.finiteAlphabet
  RigidCompetitor.decidableAlphabet RigidCompetitor.finiteBoundary

variable {G V P : Type} [Group G] [MulAction G P] {t : Rooted V} {a : Action G V t}
variable (d : Domain a) [Fintype (Orbit a)] [Fintype (EdgeClass a)]
local instance instFintypePorts_wNWiltonRigidGroupPairImprovement (o : Orbit a) : Fintype (Ports d o) := Fintype.ofFinite _

variable (rigid : Orbit a → Prop) (B : Placement (replacement d rigid))

private theorem replacement_kept_port (two : ∀ r : RigidVertex rigid, 2 ≤ valence (incidence d rigid) r)
    (someRigid : Nonempty (RigidVertex rigid)) (o : Orbit a) (x : vertexCopies d rigid o) :
    ∃ p : Ports d o, x ∈ (replacement d rigid).retainedAt p := by
  by_cases isRigid : rigid o
  · let _ : Nontrivial (Ports d o) :=
      Fintype.one_lt_card_iff_nontrivial.mp (lt_of_lt_of_le (by decide) (two ⟨o, isRigid⟩))
    obtain ⟨p, ne⟩ := exists_ne (rigidCopies d rigid o isRigid x).1
    exact ⟨p, (replacement_retained_at d rigid o p x).mpr
      ((atIncidence_rigid_iff d rigid o isRigid p x).mpr ne.symm)⟩
  · obtain ⟨r⟩ := someRigid
    let _ : Nontrivial (Ports d r.val) :=
      Fintype.one_lt_card_iff_nontrivial.mp (lt_of_lt_of_le (by decide) (two r))
    let p := Classical.choice (inferInstance : Nonempty (Ports d r.val))
    let e := oriented d r.val p
    have different : e.src ≠ e.dst := (show (WellNestedWordProblem.Geometry.TreeSplitting.graph t).Adj _ _ from e.edge).ne
    let _ : Nontrivial V := ⟨⟨e.src, e.dst, different⟩⟩
    obtain ⟨y, adj⟩ :=
      (WellNestedWordProblem.Geometry.TreeSplitting.is_tree t).connected.preconnected.exists_adj_of_nontrivial (d.point o)
    obtain ⟨q, _, _⟩ := germ_cover d o y adj
    exact ⟨q, (replacement_retained_at d rigid o q x).mpr (atIncidence_whole_surjective d rigid o isRigid q x)⟩

set_option maxHeartbeats 2350000 in
/-- The actual copied components, represented by finite free bases,
constitute a strict competitor as soon as their projected stars are
relatively irreducible. -/
theorem replacement_rigid_competitor_realized {I E : Type} [Fintype I] [Fintype E]
    (ambient : FreeGroup E ≃* G)
    {X : Orbit a → Type} [∀ o, Fintype (X o)]
    (vertexBasis : ∀ o, Fix a (d.point o) ≃* FreeGroup (X o)) (no : NoInversion a)
    (cyclic : ∀ e : Edge t, ∃ z : Rim (a := a) e,
      (∀ h : Rim (a := a) e, ∃ n : ℤ, z ^ n = h) ∧ ¬ IsOfFinOrder (z : G))
    (two : ∀ r : RigidVertex rigid, 2 ≤ valence (incidence d rigid) r)
    (nonneg : ∀ r : RigidVertex rigid, 1 ≤ Nat.card (X r.val))
    (active : ∃ r : RigidVertex rigid, 1 < Nat.card (X r.val))
    (site : P → V) (move : ∀ (g : G) (p : P), site (g • p) = a.act g (site p))
    (nonrigid : ∀ p : P, ¬ rigid (orbitOf a (site p)))
    (target : I → G) (base : I → P)
    (names : Bijective (fun i => (⟦base i⟧ : MulAction.orbitRel.Quotient G P)))
    (stab : ∀ i, MulAction.stabilizer G (base i) = Subgroup.zpowers (target i))
    (live : ∀ i, ¬ IsOfFinOrder (target i))
    (local_ : ∀ (c : B.Components) (v : c), B.ProjectedIrreducible c site move v) :
    ∃ W : RigidCompetitor target (fullDegree d rigid) (Nat.card E),
      ∀ q : W.Components, ∃ c : B.Components,
        Nonempty (B.ComponentGroup c ≃* FreeGroup (W.Alphabet q)) := by
  classical
  let _ : ∀ o, Finite ((replacement d rigid).VertexCopy o) := vertexCopies_finite d rigid
  let _ : IsFreeGroup G := IsFreeGroup.ofMulEquiv ambient
  let _ := vertexMulAction a
  let _ := B.sheetAction
  let _ := B.finite_component_orbits
  let _ := Fintype.ofFinite B.ComponentOrbit
  obtain ⟨rim, f, labelled, incl, degrees, mark, _, uniform⟩ :=
    replacement_component_maps (d := d) (rigid := rigid) (R := B) (site := site) (move := move)
      nonrigid target base names stab
  let J (q : B.ComponentOrbit) := B.ComponentPeripheralOrbit site move q.out
  let _ : Finite (Σ q, J q) := Finite.of_injective labelled labelled.injective
  let _ (q : B.ComponentOrbit) : Finite (J q) := Finite.of_injective (Sigma.mk q) (fun _ _ eq => eq_of_heq (Sigma.mk.inj eq).2)
  let _ (q : B.ComponentOrbit) : Fintype (J q) := Fintype.ofFinite _
  choose A fin basis read using fun q : B.ComponentOrbit =>
    B.component_finite_basis q.out vertexBasis no
  have incidentFlag (c : B.Components) (v : c) : ∃ e : Upper (B.componentTree c), incident (B.componentTree c) e v := by
    obtain ⟨x, sheet⟩ := B.component_sheet_coordinate c v
    obtain ⟨p, keep⟩ := replacement_kept_port d rigid two ⟨active.choose⟩ _ x
    obtain ⟨w, adjacency, _⟩ := (B.component_germ c no v x sheet p).mp keep
    obtain ⟨e, endpoints⟩ := endpoints (B.componentTree c) adjacency
    exact ⟨e, endpoints.elim (fun h => Or.inl h.1) (fun h => Or.inr h.2)⟩
  let map (q : B.ComponentOrbit) := (f q).onBasis (basis q)
  refine ⟨{
    Components := B.ComponentOrbit
    Alphabet := A
    finiteAlphabet := fin
    decidableAlphabet := fun _ => Classical.decEq _
    Boundary := J
    rim := fun q => basis q ∘ rim q
    map := map
    irreducible := ?_
    positive := positive (incidence d rigid) two
    degree_one := degrees
    uniform := uniform
    improves := ?_ }, ?_⟩
  · intro q
    exact B.component_nonsplit site move q.out (basis q) no cyclic
      (incidentFlag q.out (B.componentRoot q.out)).choose target base stab live
      (rim q) (f q) (incl q) (degrees q) (mark q)
      (fun v => ⟨Sum.inl ⟨(incidentFlag q.out v).choose, (incidentFlag q.out v).choose_spec⟩⟩)
      (fun v => B.local_irreducible_of_projection q.out site move v (local_ q.out v))
  · have gain := replacement_euler_strict d rigid B ambient vertexBasis no cyclic two nonneg active
    have total : (∑ q : B.ComponentOrbit, ((Nat.card (A q) : ℤ) - 1)) = B.totalEuler vertexBasis no :=
      Finset.sum_congr rfl (fun q _ => congrArg (fun n : ℕ => (n : ℤ) - 1) (read q))
    rwa [← total] at gain

  · intro q
    exact ⟨q.out, ⟨basis q⟩⟩

set_option maxHeartbeats 2350000 in
/-- The actual copied components, represented by finite free bases,
constitute a strict competitor as soon as their projected stars are
relatively irreducible. -/
theorem replacement_rigid_competitor {I E : Type} [Fintype I] [Fintype E]
    (ambient : FreeGroup E ≃* G)
    {X : Orbit a → Type} [∀ o, Fintype (X o)]
    (vertexBasis : ∀ o, Fix a (d.point o) ≃* FreeGroup (X o)) (no : NoInversion a)
    (cyclic : ∀ e : Edge t, ∃ z : Rim (a := a) e,
      (∀ h : Rim (a := a) e, ∃ n : ℤ, z ^ n = h) ∧ ¬ IsOfFinOrder (z : G))
    (two : ∀ r : RigidVertex rigid, 2 ≤ valence (incidence d rigid) r)
    (nonneg : ∀ r : RigidVertex rigid, 1 ≤ Nat.card (X r.val))
    (active : ∃ r : RigidVertex rigid, 1 < Nat.card (X r.val))
    (site : P → V) (move : ∀ (g : G) (p : P), site (g • p) = a.act g (site p))
    (nonrigid : ∀ p : P, ¬ rigid (orbitOf a (site p)))
    (target : I → G) (base : I → P)
    (names : Bijective (fun i => (⟦base i⟧ : MulAction.orbitRel.Quotient G P)))
    (stab : ∀ i, MulAction.stabilizer G (base i) = Subgroup.zpowers (target i))
    (live : ∀ i, ¬ IsOfFinOrder (target i))
    (local_ : ∀ (c : B.Components) (v : c), B.ProjectedIrreducible c site move v) :
    Nonempty (RigidCompetitor target (fullDegree d rigid) (Nat.card E)) := by
  obtain ⟨W, _⟩ := replacement_rigid_competitor_realized d rigid B ambient vertexBasis no cyclic
    two nonneg active site move nonrigid target base names stab live local_
  exact ⟨W⟩

/-- In the bipartite case each retained component contains a
noncyclic vertex group, hence its own stabilizer is noncyclic. -/
theorem replacement_components_noncyclic (no : NoInversion a)
    (two : ∀ r : RigidVertex rigid, 2 ≤ valence (incidence d rigid) r)
    (someRigid : Nonempty (RigidVertex rigid))
    (edgeNoncyclic : ∀ e : Edge t, ¬ IsCyclic (Fix a e.src) ∨ ¬ IsCyclic (Fix a e.dst))
    (c : B.Components) : ¬ IsCyclic (B.ComponentGroup c) := by
  intro cyclic
  let _ := cyclic
  obtain ⟨e⟩ := B.component_has_edge c no (replacement_kept_port d rigid two someRigid)
  let edge := downward e
  have inherited (v : c) : IsCyclic (Fix a (B.baseVertex c v)) :=
    isCyclic_of_surjective (B.componentVertexGroup c v).toMonoidHom
      (B.componentVertexGroup c v).surjective
  rcases edgeNoncyclic (B.componentBaseEdge c edge) with src | dst
  · exact src (inherited edge.src)
  · exact dst (inherited edge.dst)

end

end WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.Relative.Hom.onBasis
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies.replacement_rigid_competitor

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies.replacement_rigid_competitor_realized
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies.replacement_components_noncyclic
