import WellNestedWordProblem.AnnulusSplitting.UniversalCover
import WNNormalPatternLinkDescent

/-! One-endedness of the marked group makes link crossings compact
coboundaries in the cyclic-subgroup cover of its presentation complex. -/

namespace WellNestedWordProblem.AnnulusSplitting

open Set SimpleGraph WellNestedWordProblem.GraphEnds WNExternal.OpenAI.Polyhedron
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.RayBoundary (OneEnded)
open WellNestedWordProblem.Geometry.NormalPattern.LiftedCell
open WellNestedWordProblem.AnnulusSplitting.Presentation

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusVertexLinks (a : G) [Group G] : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {G T : Type} [Group G] {ev : T → G}

theorem identityCoset_injective : Function.Injective (Geometry.Schreier.vertex (1 : G)) := by
  intro x y eq
  obtain ⟨k, hy⟩ := (Geometry.Schreier.same_coset 1 x y).mp eq
  have trivial : (letI := Geometry.Electric.Combing.toGroup G; (1 : G) ^ k * x) = x :=
    letI := Geometry.Electric.Combing.toGroup G
    by rw [one_zpow,one_mul]
  exact trivial.symm.trans hy.symm

private theorem coset_surjective (a : G) : Function.Surjective (Geometry.Schreier.vertex a) :=
  Quotient.exists_rep

private theorem schreierIdentity_subsingleton_end (m : Marking ev) (oneEnd : OneEnded ev) :
    Subsingleton (Geometry.Schreier.graph m (1 : G)).end := by
  refine ⟨fun p q => ?_⟩
  by_contra distinct
  let D := Geometry.Schreier.graph m (1 : G)
  let q₀ := Geometry.Schreier.vertex (1 : G)
  let _ := Geometry.Schreier.graphLocallyFinite m (1 : G)
  obtain ⟨S,cut⟩ := finite_cut_of_nontrivial_end (D := D) ⟨⟨p,q,distinct⟩⟩
  let F := q₀ ⁻¹' frontier D S
  have finite : F.Finite := cut.finiteFrontier.preimage identityCoset_injective.injOn
  obtain ⟨B, small, connect⟩ := oneEnd F finite
  obtain ⟨u, inside, hu⟩ := (cut.leftInfinite.sdiff (small.image q₀)).nonempty
  obtain ⟨w, outside, hw⟩ := (cut.rightInfinite.sdiff (small.image q₀)).nonempty
  obtain ⟨x, rfl⟩ := coset_surjective 1 u
  obtain ⟨y, rfl⟩ := coset_surjective 1 w
  have across {x y : G} (path : Geometry.WalkIn (MullerSchupp.Layers.Edge ev) (fun z => z ∉ F) x y) :
      q₀ x ∈ S ↔ q₀ y ∈ S := by
    induction path with
    | nil _ => rfl
    | @snoc u w path edge _ ih =>
      apply ih.trans
      by_cases same : q₀ u = q₀ w
      · rw [same]
      by_contra different
      exact path.last ⟨q₀ w, ⟨same,u,w,rfl,rfl,edge⟩,different⟩
  exact outside ((across (connect x (fun hx => hu ⟨x,hx,rfl⟩) y
    (fun hy => hw ⟨y,hy,rfl⟩))).mp inside)

section Cover

variable {V : Type} [Fintype V] [DecidableEq V] {K : AbstractSimplicialComplex V} (v : Voltage K G)

omit [Fintype V] in
private theorem cosetSheetGraph (a : G) :
    (v.sheetGraph (Geometry.Schreier.Vertex a)) = liftedGraph v a := rfl

noncomputable def regularHomeomorphIdentityCoset :
    RegularCover v ≃ₜ CosetCover v (1 : G) := by
  have injective : Function.Injective (regularToCoset v (1 : G)) := by
    rintro ⟨p,⟨s⟩⟩ ⟨q,⟨t⟩⟩ eq
    have base : p = q := congrArg (projection v 1) eq
    subst q
    have sheet : Geometry.Schreier.vertex 1 s = Geometry.Schreier.vertex 1 t :=
      congrArg (fun z : CosetCover v 1 => z.snd) eq
    rw [identityCoset_injective sheet]
  have onto : Function.Surjective (regularToCoset v (1 : G)) := by
    rintro ⟨p,q⟩
    obtain ⟨g,rfl⟩ := coset_surjective (1 : G) q
    exact ⟨⟨p,ULift.up g⟩,rfl⟩
  exact (Equiv.ofBijective _ ⟨injective,onto⟩).toHomeomorphOfContinuousOpen
    (continuous_regularToCoset v 1) (isOpenMap_regularToCoset v 1)

def identityCosetToCoset (a : G) : Geometry.Schreier.Vertex (1 : G) → Geometry.Schreier.Vertex a :=
  Quotient.lift (Geometry.Schreier.vertex a) (fun _ _ eq =>
    congrArg (Geometry.Schreier.vertex a) (identityCoset_injective (Quotient.sound eq)))

theorem identityCosetToCoset_onto (a : G) : Function.Surjective (identityCosetToCoset a) := by
  intro x
  obtain ⟨g,rfl⟩ := coset_surjective a x
  exact ⟨Geometry.Schreier.vertex 1 g,rfl⟩

theorem identityCosetToCoset_equivariant (a g : G) (s : Geometry.Schreier.Vertex (1 : G)) :
    identityCosetToCoset a (Voltage.rightAct g s) =
      Voltage.rightAct g (identityCosetToCoset a s) := by
  induction s using Quotient.inductionOn
  rfl

theorem identityCover_simplyConnected [SimplyConnectedSpace (RegularCover v)] :
    SimplyConnectedSpace (CosetCover v (1 : G)) :=
  (regularHomeomorphIdentityCoset v).toHomotopyEquiv.simplyConnectedSpace_iff.mp inferInstance

theorem identityCover_subsingleton_end (m : Marking ev) (oneEnd : OneEnded ev)
    (connected : (baseGraph K).Preconnected) {b : V}
    (loops : ∀ t : T, ∃ p : (baseGraph K).Walk b b, walkValue v p = ev t) :
    Subsingleton (liftedGraph v (1 : G)).end := by
  refine ⟨fun p q => ?_⟩
  by_contra different
  obtain ⟨s,t,ne⟩ := ((nontrivial_end_iff v 1 m connected loops).mp ⟨⟨p,q,different⟩⟩).exists_pair_ne
  exact ne ((schreierIdentity_subsingleton_end m oneEnd).elim s t)

/-- The link crossing in a cyclic cover of a one-ended group is the
coboundary of a finitely supported integral vertex function. -/
theorem linkCrossing_finitePotential_of_oneEnded (m : Marking ev) (hEnd : OneEnded ev)
    [SimplyConnectedSpace (RegularCover v)] (connected : (baseGraph K).Preconnected)
    {b : V} (loops : ∀ t : T, ∃ p : (baseGraph K).Walk b b, walkValue v p = ev t)
    (a : G) {x : V × Geometry.Schreier.Vertex a} (C : (linkGraph v x).ConnectedComponent) (k : ℤ) :
    ∃ height : V × Geometry.Schreier.Vertex a → ℤ, height.HasFiniteSupport ∧
      ∀ ⦃y z⦄, (liftedGraph v a).Adj y z →
        k * linkCrossing x (linkDirections C) y z = height z - height y := by
  let _ := identityCover_simplyConnected v
  have joined : (v.sheetGraph (Geometry.Schreier.Vertex (1 : G))).Preconnected := by
    rw [cosetSheetGraph]
    exact liftedGraph_preconnected v 1 m connected loops
  have oneEnd : Subsingleton (v.sheetGraph (Geometry.Schreier.Vertex (1 : G))).end := by
    rw [cosetSheetGraph]
    exact identityCover_subsingleton_end v m hEnd connected loops
  exact linkCrossing_finitePotential_of_cover (identityCosetToCoset a)
    (identityCosetToCoset_equivariant a) joined oneEnd (identityCosetToCoset_onto a) C k

/-- The link crossing of any multiplicity vanishes on every closed edge
walk and between the tails of every proper combinatorial line. -/
theorem linkCrossing_zero_of_oneEnded (m : Marking ev) (hEnd : OneEnded ev)
    [SimplyConnectedSpace (RegularCover v)] (connected : (baseGraph K).Preconnected)
    {b : V} (loops : ∀ t : T, ∃ p : (baseGraph K).Walk b b, walkValue v p = ev t)
    (a : G) {x : V × Geometry.Schreier.Vertex a} (C : (linkGraph v x).ConnectedComponent) (k : ℤ) :
    let f := fun y z => k * linkCrossing x (linkDirections C) y z
    (∀ u (p : (liftedGraph v a).Walk u u), walkIntegral f p = 0) ∧
      ∀ line : ProperLine (liftedGraph v a), ∃ N : ℕ,
        ∀ (i : ℤ) (n : ℕ), N ≤ i.natAbs → N ≤ (i + n).natAbs →
          ((List.range n).map (fun j : ℕ => f (line.atV (i + j)) (line.atV (i + j + 1)))).sum = 0 := by
  obtain ⟨height, finite, coboundary⟩ :=
    linkCrossing_finitePotential_of_oneEnded v m hEnd connected loops a C k
  exact ⟨fun _ p => (walkIntegral_eq_of_potential height coboundary p).trans (sub_self _),
    fun line => exists_zero_interval_of_finite_potential
      (fun u => by rw [linkCrossing_diag, mul_zero]) height finite coboundary line⟩

end Cover

end WellNestedWordProblem.AnnulusSplitting

#print axioms WellNestedWordProblem.AnnulusSplitting.linkCrossing_zero_of_oneEnded
