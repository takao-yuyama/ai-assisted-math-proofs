import WellNestedWordProblem.RelativeSurfaceMaps.ReplacementCompleteStars
import WellNestedWordProblem.RelativeSurfaceMaps.FullCoveredStars
import WellNestedWordProblem.RelativeSurfaceMaps.CoverFlagElevations
import WellNestedWordProblem.RelativeSurfaceMaps.FreePairFamily
import WNBassFiniteVertexStabilizers

/-! The rigid-vertex improvement for a marked bipartite cyclic
decomposition, including passage to and descent from the clean cover. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies

open Function MullerSchupp.GroupTree MullerSchupp.GroupTreeSubdivision WellNestedWordProblem.BassSerre WellNestedWordProblem.BassSerre.CyclicVertex WNPlane.FreeFactors
open WellNestedWordProblem.GraphPair.Whitehead WellNestedWordProblem.GraphPair.Whitehead.BoundaryCut WellNestedWordProblem.RelativeSurfaceMaps.CoverPorts
open WellNestedWordProblem.RelativeSurfaceMaps.Relative
attribute [local instance] WNPlane.projectInstance
attribute [local instance] Classical.propDecidable

noncomputable section

variable {G V I P E : Type} [Group G] [MulAction G P] [Fintype I] [Fintype E]
variable {T : Rooted V} [Nontrivial V] {a : Action G V T}
variable (d : Domain a) [Fintype (Orbit a)] [∀ o, Fintype (Ports d o)]
variable (red rigid : Orbit a → Prop)
variable (no : NoInversion a) (finite : FiniteEdgeOrbits a)
variable (rim : ∀ e : Edge T, Rim (a := a) e)
variable (span : ∀ (e : Edge T) (h : Rim (a := a) e), ∃ n : ℤ, rim e ^ n = h)
variable (infinite : ∀ e : Edge T, ¬ IsOfFinOrder (rim e : G))

variable {X : {o : Orbit a // ¬ red o} → Type}
variable [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [∀ i, Nontrivial (X i)]
variable (word : ∀ i : {o : Orbit a // ¬ red o}, Multiword (Ports d i.val) (X i))
variable (chart : ∀ i, Marked d i.val (fun q => rim (representative d q)) (word i))
variable (min : ∀ i, Minimal (word i))
variable (live : ∀ i j, 0 < (word i j).length)
variable (unsplit : ∀ i, ¬ HasFreeSplitting (word i))

variable (site : P → V) (move : ∀ (g : G) (p : P), site (g • p) = a.act g (site p))
variable (target : I → G) (base : I → P)
variable (names : Bijective (fun i => (⟦base i⟧ : MulAction.orbitRel.Quotient G P)))
variable (stabs : ∀ i, MulAction.stabilizer G (base i) = Subgroup.zpowers (target i))
variable (targetLive : ∀ i, ¬ IsOfFinOrder (target i))

include no finite rim span infinite word chart min live unsplit move base names stabs targetLive

set_option maxHeartbeats 2400000 in
/-- Apply the replacement in a normal cover with clean rigid lifts,
and express the strict Euler improvement over the original marked pair. -/
theorem rigid_competitor_from_clean_normal_cover
    (ambient : FreeGroup E ≃* G)
    (bipartite : ∀ e : Edge T, ¬ red (orbitOf a e.src) ∨ ¬ red (orbitOf a e.dst))
    (rigidGreen : ∀ o, rigid o → ¬ red o)
    (someRigid : Nonempty (RigidVertex rigid))
    (cyclic : ∀ v, red (orbitOf a v) → IsCyclic (Fix a v))
    (noncyclic : ∀ v, ¬ red (orbitOf a v) → ¬ IsCyclic (Fix a v))
    (cyclicFlags : ∀ v, red (orbitOf a v) → Nontrivial (VertexStar T (VertexPeripherals site) v))
    (peripheralRed : ∀ p : P, red (orbitOf a (site p)))
    {Q : Type} [Group Q] [Fintype Q] (π : G →* Q) (onto : Surjective π)
    (clean : ∀ v, rigid (orbitOf a v) → CleanIncidenceDeletion (coverAction a π.ker) v) :
    ∃ S : FreePairFamily target, (S.sheets : ℤ) * ((Nat.card E : ℤ) - 1) < S.defect := by
  classical
  let _ : IsMulTorsionFree G := ambient.symm.injective.isMulTorsionFree ambient.symm.toMonoidHom
  let M := π.ker
  let a' := coverAction a M
  let no' := cover_no_inversion M no
  let finite' := cover_finite_edge_orbits a M finite
  let _ : Fintype (Orbit a') := @Fintype.ofFinite _ (cover_finite_vertex_orbits a M)
  let _ : Fintype (EdgeClass a') := @Fintype.ofFinite _ (finite_edge_classes finite')
  let D := connectedDomain a'
  let rigid' : Orbit a' → Prop := rigid ∘ coverOrbit a M
  let _ := MulAction.compHom P M.subtype
  have move' (h : M) (p : P) : site (h • p) = a'.act h (site p) := move (h : G) p
  have cyclic' (e : Edge T) : ∃ z : Rim (a := a') e,
      (∀ h : Rim (a := a') e, ∃ n : ℤ, z ^ n = h) ∧ ¬IsOfFinOrder (z : M) :=
    cover_cyclic_rim a M e (rim e) (span e) (infinite e)
  have active' : Nonempty (RigidVertex rigid') := someRigid.elim (fun r => by
    refine ⟨⟨orbitOf a' (d.point r.val), ?_⟩⟩
    change rigid (orbitOf a (d.point r.val))
    rw [d.class_point]
    exact r.property)
  have noncyclic' (v : V) (green : ¬red (orbitOf a v)) : ¬IsCyclic (Fix a' v) :=
    cover_fix_noncyclic a M v (noncyclic v green)
  obtain ⟨Y, finY, freeM, rankM⟩ := normal_cover_free_basis ambient π onto
  let _ := finY
  let _ : IsFreeGroup M := IsFreeGroup.ofMulEquiv freeM
  let _ : Group.FG M := Group.fg_of_surjective (f := freeM.toMonoidHom) freeM.surjective
  have edgeGroups (x y : V) (adj : T.Adj x y) : IsCyclic (Fix a' x ⊓ Fix a' y : Subgroup M) := by
    obtain ⟨z, powers, _⟩ := cyclic' ⟨x, y, adj⟩
    exact isCyclic_iff_exists_zpowers_eq_top.mpr ⟨z, eq_top_iff.mpr (fun h _ => powers h)⟩
  have vertexBases (o : Orbit a') :
      ∃ (K : Type) (_ : Fintype K), Nonempty (Fix a' (D.point o) ≃* FreeGroup K) := by
    let _ := fg_fix_of_cyclic_edges a' no' finite' edgeGroups (D.point o)
    let f := IsFreeGroup.toFreeGroup (Fix a' (D.point o))
    let _ := finite_basis_of_fg f
    exact ⟨_, Fintype.ofFinite _, ⟨f⟩⟩
  choose B finB iso using vertexBases
  let _ (o : Orbit a') : Fintype (B o) := finB o
  let basis (o : Orbit a') := (iso o).some
  have local_ : letI := vertexPeripheralAction a' site move'
      ∀ v, LocalIrreducible a' (VertexPeripherals site) v := by
    let _ := vertexPeripheralAction a' site move'
    intro v
    by_cases redV : red (orbitOf a v)
    · exact Or.inl ⟨cover_fix_cyclic a M v (cyclic v redV), cyclicFlags v redV⟩
    · let i : {o : Orbit a // ¬ red o} := ⟨orbitOf a v, redV⟩
      let g := coord d v
      have location : a.act g (d.point i.val) = v := locates d v
      let _ := neighborAction a' v
      have full := full_covered_lift (chart i) (min i) (live i) no
        (fun q => span (representative d q)) M g (unsplit i)
      let property (x : V) : Prop :=
        letI := neighborAction a' x
        IndecomposableFlags (Fix a' x) (id : Neighbors T x → Neighbors T x)
      have based : property (a.act g (d.point i.val)) := full
      have neighbors : property v := (congrArg property location).mp based
      let _ : IsEmpty (VertexPeripherals site v) := ⟨fun p => redV (by
        rw [← p.property]
        exact peripheralRed p.val)⟩
      let f := vertexBasisAt a' D basis v
      exact local_irreducible_from_neighbors a' (VertexPeripherals site) v
        (fun _ _ => rfl) ⟨B (orbitOf a' v), inferInstance, nontrivial_free_basis f (noncyclic' v redV), ⟨f⟩⟩
        neighbors
  obtain ⟨W⟩ := replacement_exists D rigid' no'
  let _ : Fintype (Cover.Elevation π target) := Fintype.ofFinite _
  obtain ⟨C, many⟩ := bipartite_replacement_competitor (d := D) (rigid := rigid') (B := W)
    site move' freeM basis no' cyclic' active'
    (fun v h => noncyclic' v (rigidGreen _ h))
    (fun e => (bipartite e).imp (noncyclic' e.src) (noncyclic' e.dst))
    (fun p h => rigidGreen _ h (peripheralRed p))
    clean (fun v _ => local_ v)
    (Cover.rim π onto target) (Cover.flag π onto target base)
    (Cover.flag_orbits π onto target base stabs names)
    (Cover.flag_stabilizer π onto target base stabs)
    (fun j => Cover.rim_infinite π onto target j (targetLive j.1))
  exact descend_rigid_competitor π onto rankM C many

set_option maxHeartbeats 1800000 in
/-- The strict Euler improvement of Wilton's rigid-vertex replacement,
starting with a marked bipartite cyclic decomposition. -/
theorem rigid_competitor_of_marked_cyclic_decomposition
    (ambient : FreeGroup E ≃* G)
    (bipartite : ∀ e : Edge T, ¬ red (orbitOf a e.src) ∨ ¬ red (orbitOf a e.dst))
    (rigidGreen : ∀ o, rigid o → ¬ red o)
    (someRigid : Nonempty (RigidVertex rigid))
    (cyclic : ∀ v, red (orbitOf a v) → IsCyclic (Fix a v))
    (noncyclic : ∀ v, ¬ red (orbitOf a v) → ¬ IsCyclic (Fix a v))
    (cyclicFlags : ∀ v, red (orbitOf a v) → Nontrivial (VertexStar T (VertexPeripherals site) v))
    (peripheralRed : ∀ p : P, red (orbitOf a (site p)))
    (na : ∀ i, rigid i.val → ¬ RelativeAmalgam (word i))
    (nh : ∀ i, rigid i.val → ¬ RelativeHNN (word i))
    (np : ∀ i, rigid i.val → ¬ PantsRows (word i)) :
    ∃ S : FreePairFamily target, (S.sheets : ℤ) * ((Nat.card E : ℤ) - 1) < S.defect := by
  classical
  let F : Subgroup G := ⊤
  let _ : IsFreeGroup F := IsFreeGroup.ofMulEquiv (ambient.trans Subgroup.topEquiv.symm)
  let atGreen (i : RigidVertex rigid) : {o : Orbit a // ¬ red o} := ⟨i.val, rigidGreen i.val i.property⟩
  obtain ⟨N, good⟩ := simultaneous_clean_stars d rigid (fun q => rim (representative d q))
    (fun i => word (atGreen i)) (fun i => chart (atGreen i)) F no
    (fun q => span (representative d q))
    (fun i => min (atGreen i)) (fun i => live (atGreen i)) (fun i => unsplit (atGreen i))
    (fun i => na (atGreen i) i.property) (fun i => nh (atGreen i) i.property)
    (fun i => np (atGreen i) i.property)
  let M := N.toSubgroup
  let Q := G ⧸ M
  let _ : Fintype Q := Fintype.ofFinite Q
  let π : G →* Q := QuotientGroup.mk' M
  have below : π.ker ≤ M := (QuotientGroup.ker_mk' M).le
  have clean (v : V) (rigidV : rigid (orbitOf a v)) :
      CleanIncidenceDeletion (coverAction a π.ker) v :=
    locates d v ▸ good π.ker below ⟨orbitOf a v, rigidV⟩ (coord d v)
  exact rigid_competitor_from_clean_normal_cover d red rigid no finite rim span infinite
    word chart min live unsplit site move target base names stabs targetLive ambient
    bipartite rigidGreen someRigid cyclic noncyclic cyclicFlags peripheralRed π
    (QuotientGroup.mk'_surjective M) clean

end

end WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies.rigid_competitor_from_clean_normal_cover
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.RigidCopies.rigid_competitor_of_marked_cyclic_decomposition
