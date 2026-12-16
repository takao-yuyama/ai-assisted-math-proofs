import WellNestedWordProblem.AnnulusSplitting.PresentationFundamentalGroup

/-! The regular cover of the finite simplicial presentation is simply connected. -/

namespace WellNestedWordProblem.AnnulusSplitting.Presentation

open SimpleGraph WNExternal.OpenAI.Polyhedron
open Path.Homotopic.Quotient (mk_surjective refl_trans trans_refl symm_trans trans_assoc)
open WellNestedWordProblem.Geometry.Electric.Combing (ordinaryWord)
open scoped Topology

noncomputable section

local notation "Q" => Path.Homotopic.Quotient

/-- For a quotient covering of a path-connected space, bijective monodromy
at one sheet implies simple connectivity of the total space. -/
theorem simplyConnected_of_bijective_monodromy {E X G : Type*} [TopologicalSpace E]
    [TopologicalSpace X] [PathConnectedSpace X] [Group G] [MulAction G E]
    {q : E → X} (cover : IsQuotientCoveringMap q G) (e : E)
    (bij : Function.Bijective (cover.fundamentalGroupToMulOpposite
      (⟨e,rfl⟩ : q ⁻¹' {q e}))) : SimplyConnectedSpace E := by
  let cov := cover.isCoveringMap
  let base : q ⁻¹' {q e} := ⟨e,rfl⟩
  have joined (z : E) : Joined e z := by
    let fiber : q ⁻¹' {q z} := ⟨z,rfl⟩
    let γ := Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath (q z) (q e))
    let finish := cov.monodromy γ fiber
    obtain ⟨g, eq⟩ := cover.apply_eq_iff_mem_orbit.mp finish.property
    obtain ⟨loop, g_value⟩ := bij.surjective (MulOpposite.op g)
    have arrives : cov.monodromy loop.toPath base = finish :=
      Subtype.ext (((cover.fundamentalGroupToMulOpposite_apply_eq_Iff (e := base)).mp g_value).symm.trans eq)
    let first := (cov.liftPathQuotient loop.toPath base).cast rfl
      (congrArg Subtype.val arrives.symm)
    let last := cov.liftPathQuotient γ fiber
    obtain ⟨p, _⟩ := mk_surjective (first.trans last.symm)
    exact ⟨p⟩
  have atRoot (p : Q e e) : p = Path.Homotopic.Quotient.refl e := by
    let q' : C(E,X) := ⟨q,cov.continuous⟩
    have fixed : cov.monodromy (p.map q') base = base := cov.monodromy_map p
    have one := (cover.fundamentalGroupToMulOpposite_eq_one_iff (e := base)
      (γ := FundamentalGroup.fromPath (p.map q'))).mpr fixed
    have eq := bij.injective (one.trans (map_one _).symm)
    exact cov.injective_path_homotopic_map e e eq
  apply simply_connected_iff_loops_nullhomotopic.mpr
  refine ⟨⟨⟨e⟩, fun x y => (joined x).symm.trans (joined y)⟩, ?_⟩
  intro x p
  let a := Path.Homotopic.Quotient.mk (joined x).some
  have contracted := atRoot ((a.trans (Path.Homotopic.Quotient.mk p)).trans a.symm)
  apply Path.Homotopic.Quotient.eq.mp
  calc
    Path.Homotopic.Quotient.mk p = (a.symm.trans ((a.trans (Path.Homotopic.Quotient.mk p)).trans a.symm)).trans a := by
      symm
      simp only [trans_assoc]
      rw [← trans_assoc a.symm a _, symm_trans, refl_trans, trans_refl]
    _ = Path.Homotopic.Quotient.refl x := by rw [contracted, trans_refl, symm_trans]

variable {V : Type} [Fintype V] [DecidableEq V] {K : AbstractSimplicialComplex V}

/-- The realization of a connected one-skeleton is path-connected. -/
theorem carrier_pathConnected (b : V) (connected : (baseGraph K).Preconnected) :
    PathConnectedSpace (Carrier K) := by
  have joined (x : Carrier K) : Joined (vertex K b) x := by
    obtain ⟨a, ha⟩ := exists_positive K x
    obtain ⟨w⟩ := connected b a
    exact ⟨(walkPath w).trans (radialPath ha)⟩
  exact ⟨⟨vertex K b⟩, fun x y => (joined x).symm.trans (joined y)⟩

variable {T G : Type} [Fintype T] [DecidableEq T] [Group G]

attribute [local instance] deckAction

/-- The specified regular voltage covering is a universal cover of the
geometric realization of the given finite presentation. -/
theorem markedRegularCover_simplyConnected (ev : T → G) (words : List (List (T × Bool)))
    (valid : ∀ w ∈ words, FreeGroup.lift ev (ordinaryWord w) = 1)
    (surjective : Function.Surjective (FreeGroup.lift ev))
    (kernel : (FreeGroup.lift ev).ker = Subgroup.normalClosure (relatorSet words)) :
    SimplyConnectedSpace (RegularCover (markedVoltage ev words valid)) := by
  let v := markedVoltage ev words valid
  let b := markedRoot words
  let _ := carrier_pathConnected b (markedComplex_preconnected words)
  let e : RegularCover v := ⟨vertex (markedComplex words) b, ULift.up (1 : G)⟩
  exact simplyConnected_of_bijective_monodromy (regularProjection_isQuotientCoveringMap v) e
    (markedFundamentalGroupEquiv ev words valid surjective kernel).bijective

end

end WellNestedWordProblem.AnnulusSplitting.Presentation
