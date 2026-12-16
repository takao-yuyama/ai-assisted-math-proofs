import WellNestedWordProblem.AnnulusSplitting.EmbeddedInput
import WellNestedWordProblem.AnnulusSplitting.LiftedSides
import WellNestedWordProblem.AnnulusSplitting.CyclicPowerCover
import WNGraphThreeCuts

/-! A lift of the midpoint track carries the whole cyclic subgroup in
the surface-type case. Its oriented cut descends to a finite cyclic
cover. Two colours above one connected side would give three relative
ends in that cover. -/
namespace WellNestedWordProblem.Classification

open Set SimpleGraph WellNestedWordProblem.GraphEnds WellNestedWordProblem.Geometry WellNestedWordProblem.AnnulusSplitting
open WellNestedWordProblem.AnnulusSplitting.Tracks WNExternal.OpenAI.Polyhedron
open WellNestedWordProblem.AnnulusSplitting.Presentation WellNestedWordProblem.Geometry.RayBoundary
open MullerSchupp.CenterGeometry (Marking)
attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusSurfaceTrack {G : Type} [Group G] {a : G} : DiscreteTopology (Schreier.Vertex a) := ⟨rfl⟩

variable {V G T : Type} [Fintype V] [DecidableEq V] [Group G] {ev : T → G}
variable {K : AbstractSimplicialComplex V} (v : Voltage K G) (m : Marking ev) (a : G)

private theorem three_relative_ends_of_disjoint_lifted_cuts
    (connected : (baseGraph K).Preconnected) {b : V}
    (loops : ∀ t : T, ∃ w : (baseGraph K).Walk b b, walkValue v w = ev t)
    (parts : Fin 3 → Set (V × Schreier.Vertex a))
    (apart : Pairwise fun i j => Disjoint (parts i) (parts j))
    (cuts : ∀ i, FiniteCut (liftedGraph v a) (parts i)) :
    ThreeRelativeEnds m a := by
  let _ := Schreier.graphLocallyFinite m a
  apply (threeRelativeEnds_iff m a).mpr
  exact exists_three_ends_of_disjoint_finiteCuts (Schreier.graph_preconnected m a)
    (fun i => (fun s => (b,s)) ⁻¹' parts i) (fun _ _ ne => (apart ne).preimage _)
    (fun i => finiteCut_on_base_fiber v a m connected loops (cuts i))

/-- Three ends in the lifted presentation graph give three relative
ends of the subgroup in the marked Cayley graph. -/
theorem three_relative_ends_of_liftedGraph
    (connected : (baseGraph K).Preconnected) {b : V}
    (loops : ∀ t : T, ∃ w : (baseGraph K).Walk b b, walkValue v w = ev t)
    (ends : ∃ e : Fin 3 → (liftedGraph v a).end, Function.Injective e) : ThreeRelativeEnds m a := by
  let D := liftedGraph v a
  let _ := graphLocallyFinite v a
  have joined := liftedGraph_preconnected v a m connected loops
  obtain ⟨B,C,distinct,infinite⟩ := (end_family_iff_infinite_complement_components joined 3).mp ends
  have apart : Pairwise fun i j => Disjoint (C i).supp (C j).supp :=
    fun _ _ ne => ComponentCompl.pairwise_disjoint (distinct.ne ne)
  apply three_relative_ends_of_disjoint_lifted_cuts v m a connected loops (fun i => (C i).supp) apart
  intro i
  obtain ⟨j,ne⟩ := exists_ne i
  refine ⟨infinite i,(infinite j).mono (fun _ hj hi => Set.disjoint_left.mp (apart ne) hj hi),?_⟩
  have small := B.finite_toSet.union (B.finite_toSet.biUnion (fun x _ => Set.toFinite (D.neighborSet x)))
  apply small.subset
  rintro x ⟨y,xy,cross⟩
  by_cases hx : x ∈ B
  · exact Or.inl hx
  by_cases hy : y ∈ B
  · exact Or.inr (mem_iUnion₂.mpr ⟨y,hy,xy.symm⟩)
  exact (cross ⟨fun h => ComponentCompl.mem_of_adj x y h hy xy,
    fun h => ComponentCompl.mem_of_adj y x h hx xy.symm⟩).elim

private theorem connected_cut_colour_of_no_three
    (connected : (baseGraph K).Preconnected) {b : V}
    (loops : ∀ t : T, ∃ w : (baseGraph K).Walk b b, walkValue v w = ev t)
    {n : ℕ} (positive : 0 < n) (noThree : ¬ ThreeRelativeEnds m (a^n))
    {S : Set (V × Schreier.Vertex a)} {U : Set (V × Schreier.Vertex (a^n))}
    (cut : FiniteCut (liftedGraph v a) S) (inside : ((liftedGraph v a).induce S).Preconnected)
    (constant : ∀ {x y}, (liftedGraph v (a^n)).Adj x y →
      powerGraphToCoset v a n x ∈ S → powerGraphToCoset v a n y ∈ S → (x ∈ U ↔ y ∈ U)) :
    ¬ ((powerGraphToCoset v a n ⁻¹' S ∩ U).Nonempty ∧
      (powerGraphToCoset v a n ⁻¹' S ∩ Uᶜ).Nonempty) := by
  rintro ⟨hit,miss⟩
  have finite := finite_preimage_powerGraphToCoset v a positive cut.finiteFrontier
  obtain ⟨parts,apart,cuts⟩ := exists_three_disjoint_finiteCuts_of_split_lift (powerGraphToCoset v a n)
    (powerGraphToCoset_surjective v a n) (fun e => powerGraphToCoset_lift v a n e) cut inside finite
    (fun adj hx hy => constant adj hx hy) hit miss
  exact noThree (three_relative_ends_of_disjoint_lifted_cuts v m (a^n) connected loops parts apart cuts)

omit [Fintype V] [DecidableEq V] in
private theorem complementary_finiteCut {D : SimpleGraph (V × Schreier.Vertex a)}
    {S : Set (V × Schreier.Vertex a)} (cut : FiniteCut D S) : FiniteCut D Sᶜ where
  leftInfinite := cut.rightInfinite
  rightInfinite := by simpa only [compl_compl] using cut.leftInfinite
  finiteFrontier := cut.finiteFrontier.subset (fun _ ⟨y,adj,cross⟩ =>
    ⟨y,adj,fun same => cross (not_congr same)⟩)

/-- In surface type, the entire inverse image of the compact midpoint
track is a single component in the universal cover. -/
theorem regularMidpointGraph_preconnected_of_at_most_two_relative_ends
    [SimplyConnectedSpace (CosetCover v (1 : G))]
    (baseConnected : (baseGraph K).Preconnected) {b : V}
    (loops : ∀ t : T, ∃ w : (baseGraph K).Walk b b, walkValue v w = ev t)
    (one : Subsingleton (liftedGraph v (1 : G)).end)
    (noThree : ∀ n : ℕ, 0 < n → ¬ ThreeRelativeEnds m (a^n))
    {S : Set (V × Schreier.Vertex a)} (cut : FiniteCut (liftedGraph v a) S)
    (inside : ((liftedGraph v a).induce S).Preconnected)
    (outside : ((liftedGraph v a).induce Sᶜ).Preconnected) :
    (regularMidpointGraph v a S).Preconnected := by
  classical
  intro e f
  let C := (regularMidpointGraph v a S).connectedComponentMk e
  let connected := liftedGraph_preconnected v (1 : G) m baseConnected loops
  have infinite := infinite_regular_midpoint_component v a connected one cut inside outside C
  obtain ⟨k,hk,stable⟩ := exists_nontrivial_power_stabilizing_regular_midpoint_component v a cut C infinite
  let A := regularMidpointStabilizer v a C
  have hasPositive : ∃ n : ℕ, 0 < n ∧ (n : ℤ) ∈ A := by
    have hz : k ≠ 0 := fun eq => hk (by simp [eq])
    have hkA : k ∈ A := stable
    cases k with
    | ofNat n =>
      have nz : n ≠ 0 := fun zero => hz (by subst n; rfl)
      exact ⟨n,Nat.pos_of_ne_zero nz,hkA⟩
    | negSucc n =>
      exact ⟨n+1,by omega,by simpa using A.neg_mem hkA⟩
  obtain ⟨n,pn,hn⟩ := hasPositive
  let π := identityGraphToCoset v a
  let σ := identityGraphToCoset v (a^n)
  let τ := powerGraphToCoset v a n
  obtain ⟨U,edges,_,_,_,_⟩ := exists_regular_component_cut v a connected cut inside outside C
  let U' := σ '' U
  have mem_quotient (x : V × Schreier.Vertex (1 : G)) : σ x ∈ U' ↔ x ∈ U := by
    constructor
    · rintro ⟨y,hy,same⟩
      obtain ⟨j,moved⟩ := same_fiber_translate same
      have multiple : (n : ℤ)*j ∈ A := by
        rw [mul_comm]
        simpa only [Int.zsmul_eq_mul] using A.zsmul_mem hn j
      have member : (a^n)^j ∈ regularMidpointDeckStabilizer v a C :=
        ⟨(n : ℤ)*j,multiple,by rw [zpow_mul,zpow_natCast]⟩
      have action := Set.ext_iff.mp (regular_component_cut_invariant v a connected edges member) y
      exact moved ▸ action.mpr hy
    · exact fun hx => ⟨x,hx,rfl⟩
  have on_cut {x y : V × Schreier.Vertex (1 : G)}
      (cross : (x,y) ∈ crossingEdges (liftedGraph v 1) U) : π x ∈ S ∧ π y ∉ S := by
    have member : (x,y) ∈ componentCrossingEdges C := edges ▸ cross
    exact (componentCrossingEdges_subset C member).2
  have stays {x y} (adj : (liftedGraph v 1).Adj x y)
      (same : π x ∈ S ↔ π y ∈ S) : x ∈ U ↔ y ∈ U := by
    constructor
    · intro hx
      by_contra hy
      obtain ⟨left,right⟩ := on_cut ⟨adj,hx,hy⟩
      exact right (same.mp left)
    · intro hy
      by_contra hx
      obtain ⟨left,right⟩ := on_cut ⟨adj.symm,hy,hx⟩
      exact right (same.mpr left)
  have agrees {x y} (adj : (liftedGraph v (a^n)).Adj x y)
      (same : τ x ∈ S ↔ τ y ∈ S) : x ∈ U' ↔ y ∈ U' := by
    obtain ⟨u,hu⟩ := identityGraphToCoset_surjective v (a^n) x
    obtain ⟨w,uw,hw⟩ := identityGraphToCoset_lift (v := v) (a := a^n) (hu.symm ▸ adj)
    rw [← hu,← hw] at same ⊢
    rw [mem_quotient,mem_quotient]
    exact stays uw (by simpa only [σ,τ,π,powerGraphToCoset_identity] using same)
  have belongs : e.val ∈ crossingEdges (liftedGraph v 1) U :=
    edges.symm ▸ ⟨e,(C.mem_supp_iff e).mpr rfl,rfl⟩
  have compose (u : V × Schreier.Vertex (1 : G)) : τ (σ u) = π u := powerGraphToCoset_identity v a n u
  have left : (τ ⁻¹' S ∩ U').Nonempty :=
    ⟨σ e.val.1,show τ (σ e.val.1) ∈ S from (compose _).symm ▸ e.property.2.1,
      (mem_quotient _).mpr belongs.2.1⟩
  have right : (τ ⁻¹' Sᶜ ∩ U'ᶜ).Nonempty :=
    ⟨σ e.val.2,show τ (σ e.val.2) ∈ Sᶜ from (compose _).symm ▸ e.property.2.2,
      mt (mem_quotient _).mp belongs.2.2⟩
  have positiveSide : τ ⁻¹' S ⊆ U' := by
    intro x hx
    by_contra wrong
    exact connected_cut_colour_of_no_three v m a baseConnected loops pn (noThree n pn) cut inside
      (fun adj h₁ h₂ => agrees adj (iff_of_true h₁ h₂)) ⟨left,⟨x,hx,wrong⟩⟩
  have negativeSide : τ ⁻¹' Sᶜ ⊆ U'ᶜ := by
    intro x hx wrong
    exact connected_cut_colour_of_no_three v m a baseConnected loops pn (noThree n pn)
      (complementary_finiteCut a cut) outside (fun adj h₁ h₂ => agrees adj (iff_of_false h₁ h₂))
      ⟨⟨x,hx,wrong⟩,right⟩
  have original (x : V × Schreier.Vertex (1 : G)) : π x ∈ S ↔ x ∈ U := by
    have same := mem_quotient x
    exact ⟨fun h => same.mp (positiveSide (show τ (σ x) ∈ S from (compose x).symm ▸ h)),
      fun h => by_contra (fun out => negativeSide (show τ (σ x) ∈ Sᶜ from (compose x).symm ▸ out)
        (same.mpr h))⟩
  have boundary : f.val ∈ crossingEdges (liftedGraph v 1) U :=
    ⟨f.property.1,(original _).mp f.property.2.1,mt (original _).mpr f.property.2.2⟩
  exact ConnectedComponent.exact ((mem_componentCrossingEdges_iff C f).mp (edges ▸ boundary))

omit [Fintype V] in
/-- When the lifted track is connected, its deck stabilizer is exactly
the cyclic subgroup defining the original quotient. -/
theorem regularMidpointDeckStabilizer_eq_zpowers_of_preconnected
    {S : Set (V × Schreier.Vertex a)} (joined : (regularMidpointGraph v a S).Preconnected)
    (C : (regularMidpointGraph v a S).ConnectedComponent) :
    regularMidpointDeckStabilizer v a C = Subgroup.zpowers a := by
  have all (I J : (regularMidpointGraph v a S).ConnectedComponent) : I = J :=
    I.ind (fun i => J.ind (fun j => ConnectedComponent.sound (joined i j)))
  ext g
  constructor
  · rintro ⟨j,_,rfl⟩
    exact Subgroup.zpow_mem_zpowers a j
  · intro mem
    obtain ⟨j,rfl⟩ := Subgroup.mem_zpowers_iff.mp mem
    exact ⟨j,all _ _,rfl⟩

/-- The minimum-cut construction produces a compact essential track
with connected lift under the surface-type hypotheses. -/
theorem exists_four_point_surface_type_single_lift
    (one : OneEnded ev) (C : ℕ) (hyp : Rips.FourPoint (wordDistance m) C)
    (noThree : ∀ n : ℕ, 0 < n → ¬ ThreeRelativeEnds m (a^n))
    (ends : Nontrivial (Schreier.graph m a).end) :
    ∃ (rank : ℕ) (eval : Fin rank → G) (words : List (List (Fin rank × Bool)))
      (valid : ∀ w ∈ words, FreeGroup.lift eval (Electric.Combing.ordinaryWord w) = 1),
      let lab := markedVoltage eval words valid
      ∃ S : Set (_ × Schreier.Vertex a), FiniteCut (liftedGraph lab a) S ∧
        EssentialHalfLevel lab a S ∧ (regularMidpointGraph lab a S).Preconnected := by
  obtain ⟨rank,eval,words,valid,_,surjective,simply,_,_,_,_,_,_,_,_,data,_,_⟩ :=
    exists_four_point_embeddedInFaces_minimizer m one C hyp a ends
  let lab := markedVoltage eval words valid
  let _ : SimplyConnectedSpace (RegularCover lab) := simply
  let _ := identityCover_simplyConnected lab
  have connected := markedComplex_preconnected words
  have loops (t : T) := marked_loop_of_surjective eval words valid surjective (ev t)
  have oneEnd := identityCover_subsingleton_end lab m one connected loops
  obtain ⟨S,cut,inside,outside,_,_,essential,_,_⟩ := data
  exact ⟨rank,eval,words,valid,S,cut,essential,regularMidpointGraph_preconnected_of_at_most_two_relative_ends
    lab m a connected loops oneEnd noThree cut inside outside⟩

end WellNestedWordProblem.Classification

#print axioms WellNestedWordProblem.Classification.regularMidpointGraph_preconnected_of_at_most_two_relative_ends
#print axioms WellNestedWordProblem.Classification.regularMidpointDeckStabilizer_eq_zpowers_of_preconnected
#print axioms WellNestedWordProblem.Classification.exists_four_point_surface_type_single_lift
