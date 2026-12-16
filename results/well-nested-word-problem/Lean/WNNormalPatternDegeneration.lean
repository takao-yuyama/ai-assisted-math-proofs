import WNNormalPatternHyperbolicLength
import WNNormalPatternMinimization
import WNNormalPatternVertexLink
import Mathlib.Data.Fintype.Powerset

/-! A boundary limit of a bounded-length component gives a lifted vertex
link. The minimization argument rules out this limit when the allowed
class is closed under deletion of such a component. -/

namespace WellNestedWordProblem.Geometry.NormalPattern

open Filter Set SimpleGraph WNExternal.OpenAI.Polyhedron
open scoped BigOperators Topology

noncomputable section

variable {V G A P : Type*} [DecidableEq V] [Group G] [MulAction Gᵐᵒᵖ A]
variable {K : AbstractSimplicialComplex V} {v : Voltage K G}

namespace NormalType

/-- A component collapsing in the projected type is carried by the edges
of one lifted vertex. The common sheet propagates across an arc by
comparing the two edges' labels in their common lifted triangle. -/
theorem exists_lifted_vertex_of_collapsing_component (s : NormalType (LiftIncidence v A) P)
    {ι : Type*} {l : Filter ι} [NeBot l]
    (p : ι → P → EdgePosition) (t : P → unitInterval)
    (near : ∀ q, Tendsto (fun i => (p i q : ℝ)) l (𝓝 (t q : ℝ)))
    (bounded : ∀ g : Germ cellIncidence ((LiftedCell.incidenceCover v A).project s).edge,
      ∃ M : ℝ, ∀ᶠ i in l,
        ((LiftedCell.incidenceCover v A).project s).germLength (hyperbolicCost K) (p i) g ≤ M)
    {root : P} {u : V} (start : AtEdgeVertex (s.edge root).base (t root) u) :
    ∃ x : V × A, x.1 = u ∧ ∀ q, s.arcGraph.Reachable root q → (s.edge q).HasVertex x := by
  let π := LiftedCell.incidenceCover v A
  have startBase : AtEdgeVertex ((π.project s).edge root) (t root) u := start
  have baseAt (q : P) (hq : s.arcGraph.Reachable root q) : u ∈ (s.edge q).base.val := by
    have projected : (π.project s).arcGraph.Reachable root q := by
      rw [π.project_arcGraph s]
      exact hq
    exact ((π.project s).atEdgeVertex_of_reachable p t near bounded startBase projected).mem
  let x : V × A := (u, (s.edge root).sheet ⟨u,start.mem⟩)
  have first : (s.edge root).HasVertex x := ⟨start.mem,rfl⟩
  refine ⟨x, rfl, fun q hq => ?_⟩
  have both := s.propagate_on_component
    (T := fun j => s.arcGraph.Reachable root j ∧ (s.edge j).HasVertex x)
    hq ⟨Reachable.refl _, first⟩ (fun g h => by
      have reaches := h.1.trans (s.adj_other g).reachable
      have inFace := g.property.hasVertex h.2
      exact ⟨reaches, (s.other_incidence g).hasVertex_of_mem inFace (baseAt _ reaches)⟩)
  exact both.2

end NormalType

variable [Fintype V]

/-- Sum the lengths of the ideal chords with their multiplicities. -/
def hyperbolicLength (K : AbstractSimplicialComplex V) (n : ℕ)
    (s : NormalType (cellIncidence (K := K)) (Fin n)) (p : Positions n) : ℝ :=
  s.totalLength (hyperbolicCost K) p

theorem hyperbolicLength_nonneg (n : ℕ) (s : NormalType (cellIncidence (K := K)) (Fin n))
    (p : Positions n) : 0 ≤ hyperbolicLength K n s p := by
  unfold hyperbolicLength NormalType.totalLength
  exact div_nonneg (Finset.sum_nonneg (fun g _ => hyperbolicCost_nonneg _ _ _ _)) (by norm_num)

variable (v : Voltage K G) (A : Type*) [MulAction Gᵐᵒᵖ A]
variable (allowed : ∀ n, NormalType (LiftIncidence v A) (Fin n) → Prop)

private theorem bounded_lengthValues (n : ℕ) :
    BddBelow (lengthValues (LiftedCell.incidenceCover v A) allowed (hyperbolicLength K) n) := by
  refine ⟨0, ?_⟩
  rintro r ⟨s,_,p,rfl⟩
  exact hyperbolicLength_nonneg _ _ _

namespace MinimizingSequence

variable {v A allowed} {n : ℕ}
variable (seq : MinimizingSequence (LiftedCell.incidenceCover v A) allowed (hyperbolicLength K) n)

theorem tendsto_position_coord (r : Fin n) :
    Tendsto (fun k => (seq.positions k r : ℝ)) atTop (𝓝 (seq.limit r : ℝ)) := by
  have evaluate : Continuous (fun t : Fin n → unitInterval => (t r : ℝ)) :=
    continuous_subtype_val.comp (continuous_apply r)
  exact evaluate.continuousAt.tendsto.comp seq.position_limit

private theorem eventually_bounded_germLength (g : Germ cellIncidence seq.baseType.edge) :
    ∃ M : ℝ, ∀ᶠ k in atTop, seq.baseType.germLength (hyperbolicCost K) (seq.positions k) g ≤ M := by
  let R := sInf (lengthValues (LiftedCell.incidenceCover v A) allowed (hyperbolicLength K) n) + 1
  have total : ∀ᶠ k in atTop, hyperbolicLength K n seq.baseType (seq.positions k) ≤ R :=
    ((tendsto_order.mp seq.length_limit).2 R (lt_add_of_pos_right _ zero_lt_one)).mono (fun _ h => h.le)
  refine ⟨2*R, total.mono fun k hk => ?_⟩
  exact (seq.baseType.hyperbolic_germLength_le_twice_total (seq.positions k) g).trans
    (mul_le_mul_of_nonneg_left hk (by norm_num))

private theorem exists_vertex_link_of_atEdgeVertex {q : Fin n} {u : V}
    (source : AtEdgeVertex (seq.baseType.edge q) (seq.limit q) u) (j : ℕ) :
    ∃ x : V × A, x.1 = u ∧ ∀ r, (seq.pattern j).arcGraph.Reachable q r → ((seq.pattern j).edge r).HasVertex x := by
  have source' : AtEdgeVertex ((seq.pattern j).edge q).base (seq.limit q) u := by
    change AtEdgeVertex (((LiftedCell.incidenceCover v A).project (seq.pattern j)).edge q) (seq.limit q) u
    rw [seq.project_eq j]
    exact source
  have bounded' : ∀ g : Germ cellIncidence ((LiftedCell.incidenceCover v A).project (seq.pattern j)).edge,
      ∃ M : ℝ, ∀ᶠ k in atTop,
        ((LiftedCell.incidenceCover v A).project (seq.pattern j)).germLength
          (hyperbolicCost K) (seq.positions k) g ≤ M := by
    rw [seq.project_eq j]
    exact seq.eventually_bounded_germLength
  exact (seq.pattern j).exists_lifted_vertex_of_collapsing_component
    seq.positions seq.limit seq.tendsto_position_coord bounded' source'

theorem exists_vertex_link_of_endpoint {q : Fin n}
    (boundary : (seq.limit q : ℝ) = 0 ∨ (seq.limit q : ℝ) = 1) (j : ℕ) :
    ∃ x : V × A, ∀ r, (seq.pattern j).arcGraph.Reachable q r → ((seq.pattern j).edge r).HasVertex x := by
  obtain ⟨u, source⟩ := exists_edgeVertex_of_endpoint (seq.baseType.edge q) boundary
  obtain ⟨x,_,supported⟩ := seq.exists_vertex_link_of_atEdgeVertex source j
  exact ⟨x,supported⟩

/-- In the affine realization the entire collapsed component has coordinate
arbitrarily close to one at the common corner, on the sheet of one vertex in
each term of the minimizing sequence. -/
theorem eventually_arcs_near_lifted_vertex [TopologicalSpace A] [DiscreteTopology A] {q : Fin n}
    (boundary : (seq.limit q : ℝ) = 0 ∨ (seq.limit q : ℝ) = 1) {ε : ℝ} (positive : 0 < ε) :
    ∃ u : V, ∀ᶠ k in atTop, ∃ x : V × A, x.1 = u ∧
      ∀ g : Germ (LiftIncidence v A) (seq.pattern k).edge,
        (seq.pattern k).arcGraph.Reachable q g.vertex →
        ∀ w : unitInterval,
          let y := (seq.pattern k).realizeArc (seq.positions k) g w
          1-ε < y.1.val u ∧ v.sheetAt y u = x.2 := by
  obtain ⟨u, source⟩ := exists_edgeVertex_of_endpoint (seq.baseType.edge q) boundary
  let C := {r : Fin n // seq.baseType.arcGraph.Reachable q r}
  have close : ∀ᶠ k in atTop, ∀ r : C,
      1-ε < (edgeParameter (seq.baseType.edge r.val) (closePositions (seq.positions k) r.val)).val u := by
    apply eventually_all.mpr
    intro r
    let value (a : Fin n → unitInterval) := (edgeParameter (seq.baseType.edge r.val) (a r.val)).val u
    have continuous : Continuous value :=
      (continuous_apply u).comp (continuous_subtype_val.comp
        ((edgeParameter (seq.baseType.edge r.val)).continuous.comp (continuous_apply r.val)))
    have limit := continuous.continuousAt.tendsto.comp seq.position_limit
    have corner : AtEdgeVertex (seq.baseType.edge r.val) (seq.limit r.val) u :=
      seq.baseType.atEdgeVertex_of_reachable seq.positions seq.limit seq.tendsto_position_coord
        seq.eventually_bounded_germLength source r.property
    have one : value seq.limit = 1 := corner.coord_one
    rw [one] at limit
    exact (tendsto_order.mp limit).1 _ (by linarith)
  refine ⟨u, close.mono fun k hk => ?_⟩
  let s := seq.pattern k
  obtain ⟨x,base,supported⟩ := seq.exists_vertex_link_of_atEdgeVertex source k
  have nearVertex (r : Fin n) (reaches : s.arcGraph.Reachable q r) :
      1-ε < (s.realizeVertex (seq.positions k) r).1.val u := by
    have projected : seq.baseType.arcGraph.Reachable q r := by
      rw [← seq.project_eq k, IncidenceCover.project_arcGraph]
      exact reaches
    have bound := hk ⟨r,projected⟩
    have edgeEq : seq.baseType.edge r = (s.edge r).base :=
      congrArg (fun a => a.edge r) (seq.project_eq k).symm
    rw [edgeEq] at bound
    exact bound
  refine ⟨x,base,fun g reaches w => ?_⟩
  have hf := nearVertex g.vertex reaches
  have hl := nearVertex (s.other g).vertex (reaches.trans (s.adj_other g).reachable)
  constructor
  · rw [s.realizeArc_coord]
    rcases lt_or_eq_of_le w.property.2 with inside | endpoint
    · have f := mul_lt_mul_of_pos_left hf (sub_pos.mpr inside)
      have l := mul_le_mul_of_nonneg_left hl.le w.property.1
      nlinarith only [f,l]
    · simpa only [endpoint, sub_self, zero_mul, one_mul, zero_add] using hl
  · have inF := g.property.hasVertex (supported g.vertex reaches)
    rw [← base]
    exact (s.realizeArc_sheetAt (seq.positions k) g w ⟨x.1,inF.member⟩).trans inF.sheet

end MinimizingSequence

/-- An allowed type stays allowed when an entire component supported on
the edges of one lifted vertex is removed and the remaining vertices are numbered. -/
def CanEraseVertexComponents : Prop :=
  ∀ n (s : NormalType (LiftIncidence v A) (Fin n)), allowed n s →
    ∀ (q : Fin n) (x : V × A), (∀ r, s.arcGraph.Reachable q r → (s.edge r).HasVertex x) →
      ∀ m (numbering : Fin m ≃ {r : Fin n | ¬ s.arcGraph.Reachable q r}),
        allowed m ((s.eraseComponent q).reindex numbering)

/-- If vertex-link components can be deleted in the allowed class, the
minimum weight and the least hyperbolic length at that weight are attained. -/
theorem exists_hyperbolic_minimizer_of_erasable_vertex_components
    (witness : ∃ n s, allowed n s) (erase : CanEraseVertexComponents v A allowed) :
    ∃ (n : ℕ) (s : NormalType (LiftIncidence v A) (Fin n)) (p : Positions n),
      allowed n s ∧ (∀ m r, allowed m r → n ≤ m) ∧
      ∀ r q, allowed n r →
        hyperbolicLength K n ((LiftedCell.incidenceCover v A).project s) p ≤
          hyperbolicLength K n ((LiftedCell.incidenceCover v A).project r) q := by
  classical
  obtain ⟨n,least,⟨seq⟩⟩ := exists_minimizingSequence (LiftedCell.incidenceCover v A)
    allowed (hyperbolicLength K) witness (bounded_lengthValues v A allowed)
  have continuity : Continuous (hyperbolicLength K n seq.baseType) :=
    seq.baseType.continuous_totalLength (hyperbolicCost K) continuous_hyperbolicCost
  rcases seq.exists_minimizer_or_endpoint continuity (bounded_lengthValues v A allowed n) with
    ⟨s,p,ok,minimal⟩ | ⟨q,boundary⟩
  · exact ⟨n,s,p,ok,least,minimal⟩
  · let s := seq.pattern 0
    obtain ⟨x,supported⟩ := seq.exists_vertex_link_of_endpoint boundary 0
    let _ : Fintype {r : Fin n | ¬ s.arcGraph.Reachable q r} := Fintype.ofFinite _
    let m := Fintype.card {r : Fin n | ¬ s.arcGraph.Reachable q r}
    let e := (Fintype.equivFin {r : Fin n | ¬ s.arcGraph.Reachable q r}).symm
    have smaller : m < n := by simpa only [m,Fintype.card_fin] using s.eraseComponent_card_lt q
    have legal := erase n s (seq.allowed_pattern 0) q x supported m e
    exact (not_lt_of_ge (least m _ legal) smaller).elim

end

end WellNestedWordProblem.Geometry.NormalPattern
