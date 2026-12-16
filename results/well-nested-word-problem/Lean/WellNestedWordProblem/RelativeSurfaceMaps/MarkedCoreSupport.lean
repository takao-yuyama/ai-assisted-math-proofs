import WellNestedWordProblem.RelativeSurfaceMaps.CorePhaseCoordinates
import WellNestedWordProblem.RelativeSurfaceMaps.CoreAllEdges
import WellNestedWordProblem.RelativeSurfaceMaps.CoreCoordinates

/-! A leafless core carrying an irreducible marked pair cannot have
edges that the marked peripheral words miss. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.Relative.PhaseTracks

open WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Spanning
open WellNestedWordProblem.GraphPair.Whitehead
open WellNestedWordProblem.RelativeSurfaceMaps.GraphRoutes WellNestedWordProblem.RelativeSurfaceMaps.CoreGraph
open scoped BigOperators

variable {I J A E : Type} {target : I → FreeGroup E} {rim : J → FreeGroup A}
variable {f : Hom target rim} {word : I → Word E} {M : CoreModel f.hom.range}
variable (P : PhaseTracks f word M)

private theorem unsign {G : Type} [Group G] (K : Subgroup G) (b : Bool) (a y : G)
    (belongs : a⁻¹ * signed b y * a ∈ K) : a⁻¹ * y * a ∈ K := by
  cases b
  · simpa [signed, mul_inv_rev, mul_assoc] using K.inv_mem belongs
  · simpa only [signed, ite_true] using belongs

/-- Contracting any spanning tree preserves the relative
indecomposability of the marked source pair, even when the chosen
orientation of a boundary reverses its generator. -/
theorem contracted_nonsplit [DecidableEq E] [DecidableEq A]
    (reads : ∀ i, FreeGroup.mk (word i) = target i)
    (irreducible : ¬ HasFreeSplitting (fun j => (rim j).toWord))
    (t : Choice M.src M.dst) (base : t.tree.root = M.tree.tree.root) :
    ¬ HasFreeSplitting (fun j => contract t (P.edges j)) := by
  rintro ⟨L,R,gl,gr,nl,nr,split,carry⟩
  let identify : FreeGroup A ≃* f.hom.range := MonoidHom.ofInjective f.faithful
  let treeBasis := Model.basis M t base
  let transport := treeBasis.symm.trans split
  apply irreducible
  refine ⟨L,R,gl,gr,nl,nr,identify.trans transport, fun j => ?_⟩
  let z := identify (signed (f.sign j) (rim j))
  have read : (z : FreeGroup E) = f.turn j * FreeGroup.mk (rename M.label (P.edges j)) * (f.turn j)⁻¹ := by
    change f.hom (signed (f.sign j) (rim j)) = _
    rw [P.spelled, ← FreeGroup.pow_mk, reads]
    exact positive_peripheral_read f j
  obtain ⟨c, eq⟩ := Model.marked_closed_trace M t base (P.base j) (P.edges j)
    (P.loop j) (f.turn j) z (P.placed j) read
  obtain ⟨h,localize⟩ := carry j
  have readZ : transport z = signed (f.sign j) (transport (identify (rim j))) :=
    (signed_map (transport.toMonoidHom.comp identify.toMonoidHom) (f.sign j) (rim j)).symm
  have correspondence : split (eval (contract t (P.edges j))) =
      transport c * signed (f.sign j) (transport (identify (rim j))) * (transport c)⁻¹ := by
    calc
      _ = transport (treeBasis (eval (contract t (P.edges j)))) := by
        simp only [transport, MulEquiv.trans_apply, MulEquiv.symm_apply_apply]
      _ = _ := by
        change treeBasis (eval (contract t (P.edges j))) = c * z * c⁻¹ at eq
        rw [eq, map_mul, map_mul, map_inv, readZ]
  let k := (transport c)⁻¹ * h
  have conjugate :
      h⁻¹ * split (eval (contract t (P.edges j))) * h =
        k⁻¹ * signed (f.sign j) (transport (identify (rim j))) * k := by
    rw [correspondence]
    dsimp [k]
    group
  rw [conjugate] at localize
  refine ⟨k, ?_⟩
  rw [← mk_eval, FreeGroup.mk_toWord]
  change k⁻¹ * transport (identify (rim j)) * k ∈ Monoid.Coprod.inl.range ∨
    k⁻¹ * transport (identify (rim j)) * k ∈ Monoid.Coprod.inr.range
  exact localize.imp (unsign _ _ _ _) (unsign _ _ _ _)

theorem every_edge_twice [DecidableEq E] [DecidableEq A] [Fintype A] [Nontrivial A] [Fintype J]
    [DecidableEq M.E]
    (reads : ∀ i, FreeGroup.mk (word i) = target i)
    (irreducible : ¬ HasFreeSplitting (fun j => (rim j).toWord))
    (leafless : ∀ v, 2 ≤ degree M.src M.dst v) (e : M.E) :
    2 ≤ ∑ j, use e (P.edges j) := by
  classical
  let _ := Fintype.ofFinite M.V
  let _ := Fintype.ofFinite M.E
  have rank : 2 ≤ Nat.card (NonTree M.tree) := by
    rw [core_free_rank f M, Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card_iff_nontrivial.mpr inferInstance
  exact all_twice_at M.tree rank leafless P.edges P.base P.loop
    (P.contracted_nonsplit reads irreducible) e

private theorem uses_zero {X : Type} [DecidableEq X] (e : X) (w : Word X)
    (miss : ∀ a ∈ w, a.1 ≠ e) : use e w = 0 := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have notThis := miss a (List.mem_cons_self ..)
    have tail := ih (fun d h => miss d (List.mem_cons_of_mem _ h))
    change WellNestedWordProblem.GraphPair.Whitehead.multiplicity (e,true) w = 0 at tail
    simp [use, WellNestedWordProblem.GraphPair.Whitehead.multiplicity, notThis, tail]

theorem every_edge_read [DecidableEq E] [DecidableEq A] [Fintype A] [Nontrivial A] [Fintype J]
    (reads : ∀ i, FreeGroup.mk (word i) = target i)
    (irreducible : ¬ HasFreeSplitting (fun j => (rim j).toWord))
    (leafless : ∀ v, 2 ≤ degree M.src M.dst v) (e : M.E) :
    ∃ s : P.Visit, (P.dart s).1 = e := by
  classical
  by_contra! unread
  have zero (j : J) : use e (P.edges j) = 0 := by
    apply uses_zero
    intro a mem
    obtain ⟨k, eq⟩ := List.mem_iff_get.mp mem
    exact fun same => unread ⟨j,k⟩ ((congrArg Prod.fst eq).trans same)
  have bound := P.every_edge_twice reads irreducible leafless e
  have sumZero : ∑ j, use e (P.edges j) = 0 := by simp [zero]
  rw [sumZero] at bound
  omega

end WellNestedWordProblem.RelativeSurfaceMaps.Relative.PhaseTracks

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.Relative.PhaseTracks.contracted_nonsplit
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.Relative.PhaseTracks.every_edge_twice
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.Relative.PhaseTracks.every_edge_read
