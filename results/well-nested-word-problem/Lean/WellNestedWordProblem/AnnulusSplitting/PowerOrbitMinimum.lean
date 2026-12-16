import WellNestedWordProblem.AnnulusSplitting.FiniteFamilyCuts
import WellNestedWordProblem.AnnulusSplitting.PowerDeckCuts

/-! An orbit of aligned shortest cuts has a deck-invariant intersection.
The endpoint on a surviving crossed edge is the least endpoint supplied
by the orbit, so its coordinate is deck invariant as well. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set WellNestedWordProblem.Geometry.NormalPattern WellNestedWordProblem.GraphEnds WNExternal.OpenAI.Polyhedron

noncomputable section

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusPowerOrbitMinimum {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

private theorem nextPower {X : Type*} (σ : Equiv.Perm X) {n : ℕ} (positive : 0 < n)
    (period : σ^n = 1) (i : Fin n) :
    ∃ j : Fin n, ∀ x, (σ^i.val) (σ x) = (σ^j.val) x := by
  by_cases same : i.val + 1 < n
  · exact ⟨⟨i.val+1,same⟩,fun x => (Equiv.Perm.mul_apply (σ^i.val) σ x).symm.trans
      (congrArg (fun f : Equiv.Perm X => f x) (pow_succ σ i.val).symm)⟩
  · have wrap : i.val + 1 = n := by have := i.isLt; omega
    refine ⟨⟨0,positive⟩,fun x => ?_⟩
    change (σ^i.val) (σ x) = (σ^0) x
    rw [← Equiv.Perm.mul_apply,← pow_succ σ i.val,wrap,period,pow_zero]

private theorem previousPower {X : Type*} (σ : Equiv.Perm X) {n : ℕ} (positive : 0 < n)
    (period : σ^n = 1) (i : Fin n) :
    ∃ j : Fin n, ∀ x, (σ^j.val) (σ x) = (σ^i.val) x := by
  by_cases zero : i.val = 0
  · refine ⟨⟨n-1,by omega⟩,fun x => ?_⟩
    change (σ^(n-1)) (σ x) = (σ^i.val) x
    rw [← Equiv.Perm.mul_apply,← pow_succ,show n-1+1 = n by omega,period,zero,pow_zero]
  · refine ⟨⟨i.val-1,by have := i.isLt; omega⟩,fun x => ?_⟩
    change (σ^(i.val-1)) (σ x) = (σ^i.val) x
    rw [← Equiv.Perm.mul_apply,← pow_succ,show i.val-1+1=i.val by omega]

variable {V G : Type} [Fintype V] [DecidableEq V] [Group G] {K : AbstractSimplicialComplex V}
variable (v : Voltage K G) (a : G) (n : ℕ)

abbrev deckPowerShore (i : Fin n) (U : Set (V × Geometry.Schreier.Vertex (a^n))) :
    Set (V × Geometry.Schreier.Vertex (a^n)) :=
  {x | (powerDeckVertex a n ^ i.val) x ∈ U}

/-- A family of deck translates with transported shortest placements
has a shortest placement fixed by the deck generator. -/
theorem exists_deckInvariant_shortestCut_of_translates
    {U : Set (V × Geometry.Schreier.Vertex (a^n))} {B : Set (V × Geometry.Schreier.Vertex a)}
    (up : ShortestCut v (a^n) U) (base : FiniteCut (liftedGraph v a) B) (positive : 0 < n)
    (connected : (liftedGraph v (a^n)).Preconnected)
    (noThree : ¬ ∃ f : Fin 3 → (liftedGraph v (a^n)).end, Function.Injective f)
    (family : ∀ i : Fin n, ShortestCut v (a^n) (deckPowerShore a n i U))
    (positions : ∀ i (e : CutEdge v (a^n) (deckPowerShore a n i U))
      (d : CutEdge v (a^n) U),
      d.val = ((powerDeckVertex a n ^ i.val) e.val.1,(powerDeckVertex a n ^ i.val) e.val.2) →
        (family i).positions e = up.positions d) :
    ∃ (W : Set (V × Geometry.Schreier.Vertex (a^n))) (m : ShortestCut v (a^n) W),
      (∀ x, powerDeckVertex a n x ∈ W ↔ x ∈ W) ∧
      ∀ e d : CutEdge v (a^n) W,
        d.val = (powerDeckVertex a n e.val.1,powerDeckVertex a n e.val.2) →
          m.positions d = m.positions e := by
  let σ := powerDeckVertex (V := V) a n
  let shores (i : Fin n) : Set (V × Geometry.Schreier.Vertex (a^n)) := (σ^i.val) ⁻¹' U
  let W := finiteCutIntersection shores Finset.univ
  have period : σ^n = 1 := powerDeckVertex_period a n
  have aligned (i j : Fin n) : FiniteDifference (shores i) (shores j) :=
    powerDeckVertex_aligned_cuts v a n up.cut base positive connected noThree i.val j.val
  have nonempty : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0,positive⟩,Finset.mem_univ _⟩
  obtain ⟨m,least⟩ := exists_shortestCut_finiteIntersection v (a^n) shores family aligned nonempty
  refine ⟨W,m,?_,?_⟩
  · intro x
    change (∀ i ∈ (Finset.univ : Finset (Fin n)), (σ^i.val) (σ x) ∈ U) ↔
      (∀ i ∈ (Finset.univ : Finset (Fin n)), (σ^i.val) x ∈ U)
    constructor
    · intro left i _
      obtain ⟨j,hit⟩ := previousPower σ positive period i
      rw [← hit x]
      exact left j (Finset.mem_univ j)
    · intro right i _
      obtain ⟨j,hit⟩ := nextPower σ positive period i
      rw [hit x]
      exact right j (Finset.mem_univ j)
  · intro e d equal
    let choice (x : (V × Geometry.Schreier.Vertex (a^n)) × (V × Geometry.Schreier.Vertex (a^n))) : Set EdgePosition :=
      {p | ∃ (i : Fin n) (b : CutEdge v (a^n) U),
        b.val = ((σ^i.val) x.1,(σ^i.val) x.2) ∧ up.positions b = p}
    have describes (c : CutEdge v (a^n) W) :
        cutEndpointChoices v (a^n) shores family Finset.univ c.val = choice c.val := by
      ext p
      constructor
      · rintro ⟨i,_,edge,under,coord⟩
        have adj := powerDeckVertex_pow_adj v a n i.val edge.property.1
        let b : CutEdge v (a^n) U :=
          ⟨((σ^i.val) edge.val.1,(σ^i.val) edge.val.2),adj,edge.property.2⟩
        have identity : b.val = ((σ^i.val) c.val.1,(σ^i.val) c.val.2) :=
          congrArg (fun z => ((σ^i.val) z.1,(σ^i.val) z.2)) under
        exact ⟨i,b,identity,(positions i edge b rfl).symm.trans coord⟩
      · rintro ⟨i,b,equality,coord⟩
        have left : b.val.1 = (σ^i.val) c.val.1 := congrArg Prod.fst equality
        have right : b.val.2 = (σ^i.val) c.val.2 := congrArg Prod.snd equality
        have yes : (σ^i.val) c.val.1 ∈ U := left ▸ b.property.2.1
        have no : (σ^i.val) c.val.2 ∉ U := right ▸ b.property.2.2
        let edge : CutEdge v (a^n) (shores i) := ⟨c.val,c.property.1,yes,no⟩
        exact ⟨i,Finset.mem_univ i,edge,rfl,(positions i edge b equality).trans coord⟩
    have same : choice d.val = choice e.val := by
      rw [equal]
      ext p
      constructor
      · rintro ⟨i,b,edge,coord⟩
        obtain ⟨j,hit⟩ := nextPower σ positive period i
        exact ⟨j,b,edge.trans (Prod.ext (hit e.val.1) (hit e.val.2)),coord⟩
      · rintro ⟨i,b,edge,coord⟩
        obtain ⟨j,hit⟩ := previousPower σ positive period i
        exact ⟨j,b,edge.trans (Prod.ext (hit e.val.1).symm (hit e.val.2).symm),coord⟩
    have eLeast := least e
    have dLeast := least d
    rw [describes e] at eLeast
    rw [describes d,same] at dLeast
    exact le_antisymm (dLeast.2 eLeast.1) (eLeast.2 dLeast.1)

end
end WellNestedWordProblem.AnnulusSplitting.Tracks

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.exists_deckInvariant_shortestCut_of_translates
