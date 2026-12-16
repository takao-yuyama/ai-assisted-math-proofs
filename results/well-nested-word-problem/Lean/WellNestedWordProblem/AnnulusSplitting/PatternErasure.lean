import WellNestedWordProblem.AnnulusSplitting.VertexLinks
import WNNormalPatternLinkMultiplicity

/-! The signed edge intersection of an oriented normal pattern changes by
a finitely supported coboundary when a corner component is deleted. -/

namespace WellNestedWordProblem.Geometry.NormalPattern.NormalType

open Set SimpleGraph WellNestedWordProblem.GraphEnds WNExternal.OpenAI.Polyhedron
open WellNestedWordProblem.AnnulusSplitting WellNestedWordProblem.Geometry.NormalPattern.LiftedCell
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.RayBoundary (OneEnded)

variable {V G A P : Type} [DecidableEq V] [Group G] [MulAction Gᵐᵒᵖ A]
variable {K : AbstractSimplicialComplex V} {v : Voltage K G}
variable (s : NormalType (LiftIncidence v A) P)

/-- A sign at an endpoint measures a transverse crossing leaving that
endpoint. Across an arc the signs at the common corner agree. -/
structure Coorientation (sign : P → V → ℤ) : Prop where
  unit (p : P) {i : V} (hi : i ∈ (s.edge p).base.val) : sign p i = 1 ∨ sign p i = -1
  reverse (p : P) {i j : V} (hi : i ∈ (s.edge p).base.val)
    (hj : j ∈ (s.edge p).base.val) (different : i ≠ j) : sign p j = -sign p i
  across (g : Germ (LiftIncidence v A) s.edge) {i : V} (hi : i ∈ (s.edge g.vertex).base.val)
    (hj : i ∈ (s.edge (s.other g).vertex).base.val) :
    sign g.vertex i = sign (s.other g).vertex i

/-- The signed contribution of one pattern vertex to an oriented edge. -/
noncomputable def pointCrossing (sign : P → V → ℤ) (p : P) (u w : V × A) : ℤ :=
  open Classical in
    if (s.edge p).HasVertex u ∧ (s.edge p).HasVertex w ∧ u.1 ≠ w.1 then sign p u.1 else 0

/-- Sum the signed intersections of the pattern with an oriented edge. -/
noncomputable def signedEdgeCrossing (sign : P → V → ℤ) (u w : V × A) : ℤ :=
    ∑ᶠ p : P, s.pointCrossing sign p u w

@[simp] theorem signedEdgeCrossing_diag (sign : P → V → ℤ) (u : V × A) :
    s.signedEdgeCrossing sign u u = 0 := by
  apply finsum_eq_zero_of_forall_eq_zero
  intro p
  simp [pointCrossing]

theorem signedEdgeCrossing_symm {sign : P → V → ℤ} (orient : s.Coorientation sign) (u w : V × A) :
    s.signedEdgeCrossing sign w u = -s.signedEdgeCrossing sign u w := by
  unfold signedEdgeCrossing
  rw [← finsum_neg_distrib]
  apply finsum_congr
  intro p
  by_cases on : (s.edge p).HasVertex u ∧ (s.edge p).HasVertex w ∧ u.1 ≠ w.1
  · have inv := And.intro on.2.1 (And.intro on.1 on.2.2.symm)
    simp only [pointCrossing,ite_eq_left on,ite_eq_left inv,
      orient.reverse p on.1.member on.2.1.member on.2.2]
  · have inv : ¬ ((s.edge p).HasVertex w ∧ (s.edge p).HasVertex u ∧ w.1 ≠ u.1) :=
      fun h => on ⟨h.2.1,h.1,h.2.2.symm⟩
    simp [pointCrossing,on,inv]

def selectComponent (root : P) : NormalType (LiftIncidence v A) (s.ArcComponent root) :=
  s.restrict {p | s.arcGraph.Reachable root p} (fun g h => h.trans (s.adj_other g).reachable)

private theorem coorientation_restrict {sign : P → V → ℤ} (orient : s.Coorientation sign) (U : Set P)
    (closed : ∀ g : Germ (LiftIncidence v A) s.edge, g.vertex ∈ U → (s.other g).vertex ∈ U) :
    (s.restrict U closed).Coorientation (fun p => sign p.val) := by
  refine ⟨fun p _ hi => orient.unit p.val hi, fun p _ _ hi hj different =>
    orient.reverse p.val hi hj different, fun g _ hi hj => ?_⟩
  let h : Germ (LiftIncidence v A) s.edge := ⟨(g.vertex.val,g.face),g.property⟩
  exact orient.across h hi hj

theorem coorientation_eraseComponent {sign : P → V → ℤ} (orient : s.Coorientation sign) (root : P) :
    (s.eraseComponent root).Coorientation (fun p => sign p.val) :=
  s.coorientation_restrict orient _ _

theorem coorientation_reindex {Q : Type} (e : Q ≃ P) {sign : P → V → ℤ}
    (orient : s.Coorientation sign) : (s.reindex e).Coorientation (fun p => sign (e p)) := by
  refine ⟨fun p _ hi => orient.unit (e p) hi, fun p _ _ hi hj different =>
    orient.reverse (e p) hi hj different, fun g i hi hj => ?_⟩
  let h : Germ (LiftIncidence v A) s.edge := ⟨(e g.vertex,g.face),g.property⟩
  change sign (e g.vertex) i = sign (e (e.symm (s.other h).vertex)) i
  change i ∈ (s.edge (e (e.symm (s.other h).vertex))).base.val at hj
  rw [Equiv.apply_symm_apply] at hj ⊢
  exact orient.across h hi hj

theorem signedEdgeCrossing_reindex {Q : Type} (e : Q ≃ P) (sign : P → V → ℤ) (u w : V × A) :
    (s.reindex e).signedEdgeCrossing (fun p => sign (e p)) u w = s.signedEdgeCrossing sign u w :=
  finsum_comp_equiv e (f := fun p => s.pointCrossing sign p u w)

variable [Finite P]

private theorem signedEdgeCrossing_split (sign : P → V → ℤ) (root : P) (u w : V × A) :
    s.signedEdgeCrossing sign u w =
      (s.selectComponent root).signedEdgeCrossing (fun p => sign p.val) u w +
      (s.eraseComponent root).signedEdgeCrossing (fun p => sign p.val) u w := by
  let S : Set P := {p | s.arcGraph.Reachable root p}
  let weight := fun p => s.pointCrossing sign p u w
  have part : (∑ᶠ p ∈ S ∪ Sᶜ, weight p) =
      (∑ᶠ p ∈ S, weight p) + ∑ᶠ p ∈ Sᶜ, weight p :=
    finsum_mem_union disjoint_compl_right (Set.toFinite S) (Set.toFinite Sᶜ)
  rw [Set.union_compl_self,finsum_mem_univ,← finsum_subtype_eq_finsum_cond,
    ← finsum_subtype_eq_finsum_cond] at part
  exact part

omit [Finite P] in
private theorem select_sign_eq {sign : P → V → ℤ} (orient : s.Coorientation sign) {root : P} {x : V × A}
    (atCorner : ∀ p, s.arcGraph.Reachable root p → (s.edge p).HasVertex x)
    (p : s.ArcComponent root) : sign p.val x.1 = sign root x.1 := by
  have invariant := s.propagate_on_component
    (T := fun q => s.arcGraph.Reachable root q ∧ sign q x.1 = sign root x.1)
    p.property ⟨Reachable.refl _,rfl⟩ (fun g ⟨reach,eq⟩ => by
      have next := reach.trans (s.adj_other g).reachable
      exact ⟨next,(orient.across g (atCorner _ reach).member (atCorner _ next).member).symm.trans eq⟩)
  exact invariant.2

private theorem selectComponent_crossing {sign : P → V → ℤ} (orient : s.Coorientation sign)
    {root : P} {x : V × A} (atCorner : ∀ p, s.arcGraph.Reachable root p → (s.edge p).HasVertex x) :
    let C := (linkGraph v x).connectedComponentMk (s.componentToLink atCorner ⟨root,Reachable.refl _⟩)
    ∃ k : ℤ, ∀ ⦃u w⦄, (v.sheetGraph A).Adj u w →
      (s.selectComponent root).signedEdgeCrossing (fun p => sign p.val) u w =
        k * linkCrossing x (linkDirections C) u w := by
  classical
  let f := s.componentToLink atCorner
  let C := (linkGraph v x).connectedComponentMk (f ⟨root,Reachable.refl _⟩)
  obtain ⟨n,_,multiplicity⟩ := s.componentToLink_multiplicity atCorner ⟨root,Reachable.refl _⟩
  let k : ℤ := (n : ℤ) * sign root x.1
  have fromCorner {w : V × A} (xw : (v.sheetGraph A).Adj x w) :
      (s.selectComponent root).signedEdgeCrossing (fun p => sign p.val) x w =
        k * linkCrossing x (linkDirections C) x w := by
    let d := neighborEquivLink x ⟨w,xw⟩
    let F := {p : s.ArcComponent root // f p = d}
    have counts (p : s.ArcComponent root) :
        (s.selectComponent root).pointCrossing (fun q => sign q.val) p x w =
          if f p = d then sign root x.1 else 0 := by
      have iff : (s.edge p.val).HasVertex x ∧ (s.edge p.val).HasVertex w ↔ f p = d := by
        rw [← neighborEquivLink_eq_edge_iff xw]
        exact ⟨fun h => Subtype.ext h.symm,fun h => (congrArg Subtype.val h).symm⟩
      by_cases h : f p = d
      · have hend := iff.mpr h
        simp [pointCrossing,selectComponent,restrict_edge,h,hend.1,hend.2,xw.1.ne,
          s.select_sign_eq orient atCorner p]
      · have none : ¬ ((s.edge p.val).HasVertex x ∧ (s.edge p.val).HasVertex w ∧ x.1 ≠ w.1) :=
          fun hh => h (iff.mp ⟨hh.1,hh.2.1⟩)
        simp [pointCrossing,selectComponent,restrict_edge,h,none]
    calc
      _ = ∑ᶠ p : s.ArcComponent root, if f p = d then sign root x.1 else 0 := finsum_congr counts
      _ = ∑ᶠ _ : F, sign root x.1 := by
        have fiber := finsum_subtype_eq_finsum_cond (f := fun _ => sign root x.1) (fun p => f p = d)
        rw [fiber]
        change _ = ∑ᶠ p ∈ {p : s.ArcComponent root | f p = d}, sign root x.1
        rw [finsum_mem_def]
        apply finsum_congr
        intro p
        by_cases h : f p = d <;> simp [h]
      _ = (Nat.card F : ℤ) * sign root x.1 := by
        let _ := Fintype.ofFinite F
        simp [finsum_eq_sum_of_fintype,Nat.card_eq_fintype_card]
      _ = _ := by
        rw [show Nat.card F = if d ∈ C.supp then n else 0 from multiplicity d]
        by_cases hd : d ∈ C.supp
        · have h := (mem_linkDirections C xw).mpr hd
          simp [linkCrossing,xw.ne.symm,cutValue,h,hd,k]
        · have h := mt (mem_linkDirections C xw).mp hd
          simp [linkCrossing,xw.ne.symm,cutValue,h,hd]
  change ∃ k : ℤ, ∀ ⦃u w⦄, (v.sheetGraph A).Adj u w → _ = k * linkCrossing x (linkDirections C) u w
  refine ⟨k,fun u w edge => ?_⟩
  by_cases hu : u = x
  · subst u
    exact fromCorner edge
  by_cases hw : w = x
  · subst w
    have restrictOrient : (s.selectComponent root).Coorientation (fun p => sign p.val) :=
      s.coorientation_restrict orient _ _
    rw [(s.selectComponent root).signedEdgeCrossing_symm restrictOrient x u, fromCorner edge.symm,
      linkCrossing_symm x (linkDirections C) x u, mul_neg]
  rw [linkCrossing_off_vertex _ hu hw,mul_zero]
  apply finsum_eq_zero_of_forall_eq_zero
  intro p
  have off : ¬ ((s.edge p.val).HasVertex u ∧ (s.edge p.val).HasVertex w ∧ u.1 ≠ w.1) :=
    fun h => (eq_end_of_hasVertex h.1 h.2.1 (atCorner _ p.property) h.2.2).elim
      (fun eq => hu eq.symm) (fun eq => hw eq.symm)
  simp [pointCrossing,selectComponent,restrict_edge,off]

section CosetCover

attribute [local instance] WNPlane.projectInstance cosetAction

variable [Fintype V] {T : Type} {ev : T → G}
variable [SimplyConnectedSpace (AnnulusSplitting.Presentation.RegularCover v)]

/-- Deleting a component carried by a vertex link changes the signed
intersections by a compact coboundary in the cyclic cover of a one-ended group. -/
theorem eraseComponent_crossing_potential (m : Marking ev) (hEnd : OneEnded ev)
    (connected : (baseGraph K).Preconnected) {b : V}
    (loops : ∀ t : T, ∃ p : (baseGraph K).Walk b b, walkValue v p = ev t)
    (a : G) (s : NormalType (LiftIncidence v (Schreier.Vertex a)) P)
    {sign : P → V → ℤ} (orient : s.Coorientation sign) {root : P} {x : V × Schreier.Vertex a}
    (atCorner : ∀ p, s.arcGraph.Reachable root p → (s.edge p).HasVertex x) :
    ∃ height : V × Schreier.Vertex a → ℤ, height.HasFiniteSupport ∧
      ∀ ⦃u w⦄, (liftedGraph v a).Adj u w →
        s.signedEdgeCrossing sign u w -
          (s.eraseComponent root).signedEdgeCrossing (fun p => sign p.val) u w =
            height w - height u := by
  let C := (linkGraph v x).connectedComponentMk (s.componentToLink atCorner ⟨root,Reachable.refl _⟩)
  obtain ⟨k, crossings⟩ := s.selectComponent_crossing orient atCorner
  obtain ⟨height, finite, exactness⟩ :=
    linkCrossing_finitePotential_of_oneEnded v m hEnd connected loops a C k
  refine ⟨height,finite,fun u w edge => ?_⟩
  rw [s.signedEdgeCrossing_split sign root, add_sub_cancel_right, crossings edge, exactness edge]

private theorem list_sum_sub {X : Type} (l : List X) (f g : X → ℤ) :
    (l.map f).sum - (l.map g).sum = (l.map (fun u => f u - g u)).sum := by
  induction l with
  | nil => simp
  | cons u l ih =>
    simp only [List.map_cons,List.sum_cons,← ih]
    omega

/-- Erasing a link component preserves the signed intersection on every
closed edge walk and between the tails of every proper combinatorial line. -/
theorem eraseComponent_preserves_edge_intersection (m : Marking ev) (hEnd : OneEnded ev)
    (connected : (baseGraph K).Preconnected) {b : V}
    (loops : ∀ t : T, ∃ p : (baseGraph K).Walk b b, walkValue v p = ev t)
    (a : G) (s : NormalType (LiftIncidence v (Schreier.Vertex a)) P)
    {sign : P → V → ℤ} (orient : s.Coorientation sign) {root : P} {x : V × Schreier.Vertex a}
    (atCorner : ∀ p, s.arcGraph.Reachable root p → (s.edge p).HasVertex x) :
    let f := s.signedEdgeCrossing sign
    let g := (s.eraseComponent root).signedEdgeCrossing (fun p => sign p.val)
    (∀ u (p : (liftedGraph v a).Walk u u), walkIntegral f p = walkIntegral g p) ∧
      ∀ line : ProperLine (liftedGraph v a), ∃ N : ℕ,
        ∀ (i : ℤ) (n : ℕ), N ≤ i.natAbs → N ≤ (i + n).natAbs →
          ((List.range n).map (fun j : ℕ => f (line.atV (i + j)) (line.atV (i + j + 1)))).sum =
          ((List.range n).map (fun j : ℕ => g (line.atV (i + j)) (line.atV (i + j + 1)))).sum := by
  let f := s.signedEdgeCrossing sign
  let g := (s.eraseComponent root).signedEdgeCrossing (fun p => sign p.val)
  obtain ⟨height, finite, exactness⟩ :=
    eraseComponent_crossing_potential m hEnd connected loops a s orient atCorner
  refine ⟨fun u p => ?_,fun line => ?_⟩
  · apply sub_eq_zero.mp
    change (p.darts.map (fun d => f d.fst d.snd)).sum -
      (p.darts.map (fun d => g d.fst d.snd)).sum = 0
    rw [list_sum_sub]
    exact (walkIntegral_eq_of_potential (f := fun u w => f u w - g u w) height exactness p).trans
      (sub_self _)
  · have pauses (u : V × Schreier.Vertex a) : f u u - g u u = 0 := by simp [f,g]
    obtain ⟨N, zero⟩ := exists_zero_interval_of_finite_potential pauses height finite exactness line
    refine ⟨N,fun i n hi hn => sub_eq_zero.mp ?_⟩
    rw [list_sum_sub]
    exact zero i n hi hn

end CosetCover

end WellNestedWordProblem.Geometry.NormalPattern.NormalType

#print axioms WellNestedWordProblem.Geometry.NormalPattern.NormalType.eraseComponent_crossing_potential
#print axioms WellNestedWordProblem.Geometry.NormalPattern.NormalType.eraseComponent_preserves_edge_intersection
