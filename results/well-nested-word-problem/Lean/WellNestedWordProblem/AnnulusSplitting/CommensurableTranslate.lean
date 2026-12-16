import WellNestedWordProblem.AnnulusSplitting.CommonPowerTrace
import WellNestedWordProblem.AnnulusSplitting.CoverEquivCut
import WellNestedWordProblem.AnnulusSplitting.GeodesicDeck
import WNGeometrySchreierConjugate

/-! A translate with a common nonidentity period can be compared with a
least-complexity track in a single cyclic cover. -/

namespace WellNestedWordProblem.Geometry.Schreier

attribute [local instance] WNPlane.projectInstance

variable {G : Type} [Group G]

private theorem zpowers_power_natAbs (a : G) (j : ℤ) :
    Subgroup.zpowers (a^j.natAbs) = Subgroup.zpowers (a^j) := by
  cases j with
  | ofNat j => simp
  | negSucc j => simp [zpow_negSucc,Subgroup.zpowers_inv]

theorem exists_positive_power_subgroup_conjugacy (a g : G) {i j : ℤ}
    (equal : MulAut.conj g (a^i) = a^j) (nontrivial : a^i ≠ 1) :
    ∃ n k : ℕ, 0 < n ∧ 0 < k ∧
      (Subgroup.zpowers (a^n)).map (MulAut.conj g).toMonoidHom = Subgroup.zpowers (a^k) := by
  have inonzero : i ≠ 0 := fun h => nontrivial (by rw [h,zpow_zero])
  have jnonzero : j ≠ 0 := by
    intro h
    apply nontrivial
    apply (MulAut.conj g).injective
    simpa [h] using equal
  refine ⟨i.natAbs,j.natAbs,by omega,by omega,?_⟩
  rw [zpowers_power_natAbs,zpowers_power_natAbs,MonoidHom.map_zpowers]
  exact congrArg Subgroup.zpowers equal

end WellNestedWordProblem.Geometry.Schreier

namespace WellNestedWordProblem.Classification

open Set WellNestedWordProblem.Geometry WellNestedWordProblem.AnnulusSplitting WellNestedWordProblem.AnnulusSplitting.Tracks
open WellNestedWordProblem.AnnulusSplitting.Presentation WNExternal.OpenAI.Polyhedron
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.RayBoundary (OneEnded)
open WellNestedWordProblem.Geometry.CyclicStabilizers

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusCommensurableTranslate {G : Type} [Group G] {a : G} : DiscreteTopology (Schreier.Vertex a) := ⟨rfl⟩

variable {V G T : Type} [Fintype V] [DecidableEq V] [Group G] {ev : T → G}
variable {K : AbstractSimplicialComplex V} (v : Voltage K G) (m : Marking ev)

/-- Every deck translate that shares a nonidentity cyclic period with
a shortest regular lift is either coincident with it or disjoint. -/
theorem regularGeodesicTrace_eq_or_disjoint_commensurable_translate
    [SimplyConnectedSpace (RegularCover v)]
    (one : OneEnded ev) (connected : (baseGraph K).Preconnected) {u : V}
    (loops : ∀ t : T, ∃ p : (baseGraph K).Walk u u, walkValue v p = ev t)
    (noThree : ∀ g : G, Function.Injective (fun j : ℤ => g^j) → ¬ ThreeRelativeEnds m g)
    {a : G} (live : Function.Injective (fun j : ℤ => a^j))
    {S : Set (V × Schreier.Vertex a)} (p : ShortestCut v a S)
    (joined : (regularMidpointGraph v a S).Preconnected)
    {g : G} {i j : ℤ} (equal : MulAut.conj g (a^i) = a^j) (nontrivial : a^i ≠ 1) :
    let Z := cutGeodesicTrace v 1 (p.positions ∘ projectRegularCutEdge v a)
    let moved := v.mapTotalSheet (translateIdentity g) ⁻¹' Z
    Z = moved ∨ Disjoint Z moved := by
  obtain ⟨n,k,np,kp,compatible⟩ := Schreier.exists_positive_power_subgroup_conjugacy a g equal nontrivial
  let σ := Schreier.conjugateSheetEquiv g compatible
  have action (h : G) (x : Schreier.Vertex (a^n)) :
      σ (Voltage.rightAct h x) = Voltage.rightAct h (σ x) :=
    Schreier.conjugateSheetEquiv_rightTranslate g compatible h x
  obtain ⟨left,leftPositions⟩ := shortestCut_powerLift_of_surfaceType v m one connected loops noThree live np p
  obtain ⟨right,rightPositions⟩ := shortestCut_powerLift_of_surfaceType v m one connected loops noThree live kp p
  obtain ⟨moved,movedPositions⟩ := ShortestCut.exists_equivSheetPullback v σ action right
  have livePower : Function.Injective (fun j : ℤ => (a^n)^j) :=
    injective_zpow_iff_not_isOfFinOrder.mpr
      (fun finite => (injective_zpow_iff_not_isOfFinOrder.mp live) (finite.of_pow np.ne'))
  have ends (h : ∃ f : Fin 3 → (liftedGraph v (a^n)).end, Function.Injective f) : False :=
    noThree (a^n) livePower (three_relative_ends_of_liftedGraph v m (a^n) connected loops h)
  have compare := ShortestCut.cutGeodesicTrace_eq_or_disjoint v (a^n) left moved
    (liftedGraph_preconnected v (a^n) m connected loops) ends
    (cutNormalType_power_preconnected v a n joined)
    (arcGraph_preconnected_sheetEquivPreimage v σ action (cutNormalType_power_preconnected v a k joined))
  let L := v.mapTotalSheet (identityCosetToCoset (a^n))
  let R := v.mapTotalSheet (identityCosetToCoset (a^k))
  let tr := v.mapTotalSheet (translateIdentity g)
  let Z := cutGeodesicTrace v 1 (p.positions ∘ projectRegularCutEdge v a)
  have baseTrace : L ⁻¹' cutGeodesicTrace v (a^n) left.positions = Z := by
    rw [cutGeodesicTrace_preimage_identity,leftPositions,cutGeodesicTrace_regular_of_power]
  have rightTrace : R ⁻¹' cutGeodesicTrace v (a^k) right.positions = Z := by
    rw [cutGeodesicTrace_preimage_identity,rightPositions,cutGeodesicTrace_regular_of_power]
  have project :
      (fun z => v.mapTotalSheet (σ : Schreier.Vertex (a^n) → Schreier.Vertex (a^k)) (L z)) =
        (fun z => R (tr z)) := by
    funext z
    rcases z with ⟨x,s⟩
    induction s using Quotient.inductionOn
    rfl
  have translated : L ⁻¹' cutGeodesicTrace v (a^n) moved.positions = tr ⁻¹' Z := by
    have pulls := cutGeodesicTrace_mapSheet_preimage v
      (σ : Schreier.Vertex (a^n) → Schreier.Vertex (a^k)) action right.positions
    calc
      _ = L ⁻¹' cutGeodesicTrace v (a^n) (right.positions ∘ mapSheetCutEdge v σ action) :=
        congrArg (fun positions => L ⁻¹' cutGeodesicTrace v (a^n) positions) movedPositions
      _ = L ⁻¹' (v.mapTotalSheet (σ : Schreier.Vertex (a^n) → Schreier.Vertex (a^k)) ⁻¹'
          cutGeodesicTrace v (a^k) right.positions) := congrArg (fun W => L ⁻¹' W) pulls.symm
      _ = _ := by
        rw [preimage_preimage,project]
        change tr ⁻¹' (R ⁻¹' cutGeodesicTrace v (a^k) right.positions) = _
        rw [rightTrace]
  change Z = tr ⁻¹' Z ∨ Disjoint Z (tr ⁻¹' Z)
  rw [← translated,← baseTrace]
  exact compare.imp (congrArg (fun W => L ⁻¹' W)) (fun apart => apart.preimage L)

/-- To obtain a cyclic splitting from a shortest track, it suffices to
compare the translates whose cyclic periods have trivial intersection. -/
theorem cyclicSplitting_of_shortestCut_and_noncommensurable_translates
    [SimplyConnectedSpace (RegularCover v)]
    (dim : ∀ F ∈ K.faces, F.card ≤ 3)
    (one : OneEnded ev) (connected : (baseGraph K).Preconnected) {u : V}
    (loops : ∀ t : T, ∃ p : (baseGraph K).Walk u u, walkValue v p = ev t)
    (noThree : ∀ g : G, Function.Injective (fun j : ℤ => g^j) → ¬ ThreeRelativeEnds m g)
    {a : G} (live : Function.Injective (fun j : ℤ => a^j))
    (torsionFree : ∀ g : G, IsOfFinOrder g → g = 1)
    {S : Set (V × Schreier.Vertex a)} (p : ShortestCut v a S)
    (joined : (regularMidpointGraph v a S).Preconnected)
    (C : (regularMidpointGraph v a S).ConnectedComponent)
    (other : ∀ g : G, (∀ i j : ℤ, MulAut.conj g (a^i) = a^j → a^i = 1) →
      let Z := cutGeodesicTrace v 1 (p.positions ∘ projectRegularCutEdge v a)
      let moved := v.mapTotalSheet (translateIdentity g) ⁻¹' Z
      Disjoint Z moved ∨ Z = moved) : CyclicSplitting G := by
  refine cyclicSplitting_of_regular_geodesic_track_translates v a m dim connected loops live torsionFree
    p.cut joined C (p.positions ∘ projectRegularCutEdge v a) ?_
  intro g
  by_cases common : ∃ i j : ℤ, MulAut.conj g (a^i) = a^j ∧ a^i ≠ 1
  · obtain ⟨i,j,equal,livePeriod⟩ := common
    exact (regularGeodesicTrace_eq_or_disjoint_commensurable_translate v m one connected loops noThree
      live p joined equal livePeriod).elim Or.inr Or.inl
  · exact other g (fun i j equal => not_not.mp (fun h => common ⟨i,j,equal,h⟩))

end WellNestedWordProblem.Classification

#print axioms WellNestedWordProblem.Classification.regularGeodesicTrace_eq_or_disjoint_commensurable_translate
#print axioms WellNestedWordProblem.Classification.cyclicSplitting_of_shortestCut_and_noncommensurable_translates
