import WellNestedWordProblem.AnnulusSplitting.PatternErasure
import WellNestedWordProblem.AnnulusSplitting.CutNormalPattern
import WNNormalPatternDegeneration

/-! The finite-edge intersection formulation of essentiality suffices for
the compactness and degeneration argument for normal patterns. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set SimpleGraph WellNestedWordProblem.GraphEnds WNExternal.OpenAI.Polyhedron
open WellNestedWordProblem.Geometry.NormalPattern WellNestedWordProblem.Geometry.NormalPattern.LiftedCell
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.RayBoundary (OneEnded)

variable {U : Type}

private def lineIntegral {D : SimpleGraph U} (f : U → U → ℤ) (line : ProperLine D)
    (l r : ℕ) : ℤ :=
  ((List.range (l + r + 1)).map (fun j : ℕ =>
    f (line.atV (Int.negSucc l + j)) (line.atV (Int.negSucc l + j + 1)))).sum

/-- The signed integral vanishes on closed walks and has a nonzero stable
value between the tails of some proper edge line. -/
def EdgeEssential (D : SimpleGraph U) (f : U → U → ℤ) : Prop :=
  (∀ u (p : D.Walk u u), walkIntegral f p = 0) ∧
    ∃ line : ProperLine D, ∃ index : ℤ, index ≠ 0 ∧
      ∃ N : ℕ, ∀ l r : ℕ, N ≤ l → N ≤ r → lineIntegral f line l r = index

variable {V G T P : Type} [Fintype V] [DecidableEq V] [Group G] {ev : T → G}
variable {K : AbstractSimplicialComplex V} (v : Voltage K G) (a : G)

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusEssentialNormalPattern : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

def EssentialForEdgePaths (s : NormalType (LiftIncidence v (Geometry.Schreier.Vertex a)) P) : Prop :=
  ∃ sign, s.Coorientation sign ∧ EdgeEssential (liftedGraph v a) (s.signedEdgeCrossing sign)

omit [Fintype V] in
theorem EssentialForEdgePaths.reindex {Q : Type}
    {s : NormalType (LiftIncidence v (Geometry.Schreier.Vertex a)) P}
    (h : EssentialForEdgePaths v a s) (e : Q ≃ P) :
    EssentialForEdgePaths v a (s.reindex e) := by
  obtain ⟨sign,orient,essential⟩ := h
  refine ⟨fun p => sign (e p),s.coorientation_reindex e orient,?_⟩
  have same : (s.reindex e).signedEdgeCrossing (fun p => sign (e p)) = s.signedEdgeCrossing sign :=
    funext fun u => funext fun w => s.signedEdgeCrossing_reindex e sign u w
  rwa [same]

section Erase

variable [SimplyConnectedSpace (Presentation.RegularCover v)]
variable (m : Marking ev) (hEnd : OneEnded ev) (connected : (baseGraph K).Preconnected)
variable {b : V} (loops : ∀ t : T, ∃ p : (baseGraph K).Walk b b, walkValue v p = ev t)

include m hEnd connected loops in
theorem EssentialForEdgePaths.eraseComponent [Finite P]
    {s : NormalType (LiftIncidence v (Geometry.Schreier.Vertex a)) P}
    (h : EssentialForEdgePaths v a s) {root : P} {x : V × Geometry.Schreier.Vertex a}
    (atCorner : ∀ p, s.arcGraph.Reachable root p → (s.edge p).HasVertex x) :
    EssentialForEdgePaths v a (s.eraseComponent root) := by
  obtain ⟨sign,orient,zeros,line,index,nonzero,N,stable⟩ := h
  obtain ⟨loopsEq, linesEq⟩ :=
    s.eraseComponent_preserves_edge_intersection m hEnd connected loops a orient atCorner
  refine ⟨fun p => sign p.val, s.coorientation_eraseComponent orient root,
    fun u p => (loopsEq u p).symm.trans (zeros u p), line,index,nonzero,?_⟩
  obtain ⟨M, same⟩ := linesEq line
  refine ⟨max M N,fun l r hl hr => ?_⟩
  have start : M ≤ (Int.negSucc l).natAbs := by
    change M ≤ l + 1
    exact ((le_max_left _ _).trans hl).trans (Nat.le_succ _)
  have stop : M ≤ (Int.negSucc l + ((l + r + 1 : ℕ) : ℤ)).natAbs := by
    rw [show Int.negSucc l + ((l+r+1 : ℕ) : ℤ) = (r : ℤ) by omega]
    exact (le_max_left _ _).trans hr
  exact (same _ _ start stop).symm.trans (stable l r ((le_max_right _ _).trans hl)
    ((le_max_right _ _).trans hr))

include m hEnd connected loops in
theorem canEraseVertexComponents_of_edgeEssential :
    CanEraseVertexComponents v (Geometry.Schreier.Vertex a) (fun _ s => EssentialForEdgePaths v a s) := by
  intro n s h root x atCorner k numbering
  exact (h.eraseComponent v a m hEnd connected loops atCorner).reindex v a numbering

end Erase

section InitialCut

variable (S : Set (V × Geometry.Schreier.Vertex a))

omit [Fintype V] in
/-- Both endpoints of a cut edge are vertices of its lifted edge cell. -/
theorem cutEdgeEnds (p : CutEdge v a S) :
    (cutEdgeCell v a S p).HasVertex p.val.1 ∧ (cutEdgeCell v a S p).HasVertex p.val.2 :=
  (neighborEquivLink_eq_edge_iff (v := v) (x := p.val.1) (y := p.val.2) p.property.1
    (cutEdgeCell v a S p)).mp rfl

omit [Fintype V] in
private theorem cutEdge_colors {p : CutEdge v a S} {u w : V × Geometry.Schreier.Vertex a}
    (hu : (cutEdgeCell v a S p).HasVertex u) (hw : (cutEdgeCell v a S p).HasVertex w)
    (different : u.1 ≠ w.1) : u ∈ S ↔ w ∉ S := by
  obtain ⟨left,right⟩ := cutEdgeEnds v a S p
  rcases eq_end_of_hasVertex left right hu p.property.1.1.ne with eu | eu <;>
    rcases eq_end_of_hasVertex left right hw p.property.1.1.ne with ew | ew
  · exact (different (congrArg Prod.fst (eu.trans ew.symm))).elim
  · simp [eu,ew,p.property.2.1,p.property.2.2]
  · simp [eu,ew,p.property.2.1,p.property.2.2]
  · exact (different (congrArg Prod.fst (eu.trans ew.symm))).elim

noncomputable def cutEndpointSign (p : CutEdge v a S) (i : V) : ℤ :=
  open Classical in
    if hi : i ∈ (cutEdgeCell v a S p).base.val
    then 1 - 2 * cutValue S (i, (cutEdgeCell v a S p).sheet ⟨i,hi⟩)
    else 0

omit [Fintype V] in
theorem cutEndpointSign_at {p : CutEdge v a S} {u : V × Geometry.Schreier.Vertex a}
    (hu : (cutEdgeCell v a S p).HasVertex u) :
    cutEndpointSign v a S p u.1 = 1 - 2 * cutValue S u := by
  simp only [cutEndpointSign,dite_eq_left hu.member,hu.sheet]

omit [Fintype V] in
theorem cutNormalType_coorientation :
    (cutNormalType v a S).Coorientation (cutEndpointSign v a S) := by
  classical
  refine ⟨?_,?_,?_⟩
  · intro p i hi
    let u := (i,(cutEdgeCell v a S p).sheet ⟨i,hi⟩)
    have hu : (cutEdgeCell v a S p).HasVertex u := ⟨hi,rfl⟩
    change cutEndpointSign v a S p u.1 = 1 ∨ cutEndpointSign v a S p u.1 = -1
    rw [cutEndpointSign_at v a S hu]
    by_cases h : u ∈ S <;> norm_num [cutValue,h]
  · intro p i j hi hj different
    let u := (i,(cutEdgeCell v a S p).sheet ⟨i,hi⟩)
    let w := (j,(cutEdgeCell v a S p).sheet ⟨j,hj⟩)
    have hu : (cutEdgeCell v a S p).HasVertex u := ⟨hi,rfl⟩
    have hw : (cutEdgeCell v a S p).HasVertex w := ⟨hj,rfl⟩
    have colors := cutEdge_colors v a S hu hw different
    change cutEndpointSign v a S p w.1 = -cutEndpointSign v a S p u.1
    rw [cutEndpointSign_at v a S hu, cutEndpointSign_at v a S hw]
    by_cases h : u ∈ S
    · simp [cutValue,h,colors.mp h]
    · have inside : w ∈ S := by
        by_contra outside
        exact h (colors.mpr outside)
      simp [cutValue,h,inside]
  · intro g i hi hj
    let s := cutNormalType v a S
    have same : (s.edge g.vertex).sheet ⟨i,hi⟩ = (s.edge (s.other g).vertex).sheet ⟨i,hj⟩ :=
      (g.property.sheet_eq ⟨i,hi⟩).symm.trans ((s.other_incidence g).sheet_eq ⟨i,hj⟩)
    let u := (i,(s.edge g.vertex).sheet ⟨i,hi⟩)
    let w := (i,(s.edge (s.other g).vertex).sheet ⟨i,hj⟩)
    have hu : (cutEdgeCell v a S g.vertex).HasVertex u := ⟨hi,rfl⟩
    have hw : (cutEdgeCell v a S (s.other g).vertex).HasVertex w := ⟨hj,rfl⟩
    change cutEndpointSign v a S g.vertex u.1 = cutEndpointSign v a S (s.other g).vertex w.1
    rw [cutEndpointSign_at v a S hu,cutEndpointSign_at v a S hw]
    exact congrArg (fun t => 1 - 2 * cutValue S (i,t)) same

omit [Fintype V] in
theorem cutNormalType_signedEdgeCrossing {u w : V × Geometry.Schreier.Vertex a}
    (edge : (liftedGraph v a).Adj u w) :
    (cutNormalType v a S).signedEdgeCrossing (cutEndpointSign v a S) u w = crossingNumber S u w := by
  let s := cutNormalType v a S
  let sign := cutEndpointSign v a S
  have crossingInOut {u w : V × Geometry.Schreier.Vertex a} (edge : (liftedGraph v a).Adj u w)
      (hu : u ∈ S) (hw : w ∉ S) : s.signedEdgeCrossing sign u w = crossingNumber S u w := by
    let p₀ : CutEdge v a S := ⟨(u,w),edge,hu,hw⟩
    unfold NormalType.signedEdgeCrossing
    rw [finsum_eq_single _ p₀]
    · have ends := cutEdgeEnds v a S p₀
      have on : (s.edge p₀).HasVertex u ∧ (s.edge p₀).HasVertex w ∧ u.1 ≠ w.1 :=
        ⟨ends.1,ends.2,edge.1.ne⟩
      change s.pointCrossing sign p₀ u w = _
      simp only [NormalType.pointCrossing,ite_eq_left on]
      change cutEndpointSign v a S p₀ u.1 = _
      rw [cutEndpointSign_at v a S ends.1]
      change 1 - 2 * cutValue S u = crossingNumber S u w
      simp [crossingNumber,cutValue,hu,hw]
    · intro p different
      have notBoth : ¬ ((s.edge p).HasVertex u ∧ (s.edge p).HasVertex w ∧ u.1 ≠ w.1) := by
        rintro ⟨up,wp,ne⟩
        obtain ⟨left,right⟩ := cutEdgeEnds v a S p
        have fst : p.val.1 = u :=
          (eq_end_of_hasVertex up wp left ne).resolve_right (fun eq => hw (eq ▸ p.property.2.1))
        have snd : p.val.2 = w :=
          (eq_end_of_hasVertex up wp right ne).resolve_left (fun eq => p.property.2.2 (eq.symm ▸ hu))
        exact different (Subtype.ext (Prod.ext fst snd))
      simp only [NormalType.pointCrossing,ite_eq_right notBoth]
  change s.signedEdgeCrossing sign u w = crossingNumber S u w
  by_cases same : u ∈ S ↔ w ∈ S
  · rw [(crossingNumber_eq_zero_iff S u w).mpr same]
    apply finsum_eq_zero_of_forall_eq_zero
    intro p
    have notBoth : ¬ ((s.edge p).HasVertex u ∧ (s.edge p).HasVertex w ∧ u.1 ≠ w.1) := by
      rintro ⟨up,wp,ne⟩
      have colors := cutEdge_colors v a S up wp ne
      by_cases h : u ∈ S
      · exact colors.mp h (same.mp h)
      · exact h (colors.mpr (mt same.mpr h))
    simp only [NormalType.pointCrossing,ite_eq_right notBoth]
  by_cases h : u ∈ S
  · exact crossingInOut edge h (fun hw => same ⟨fun _ => hw,fun _ => h⟩)
  have hw : w ∈ S := by
    by_contra out
    exact same ⟨fun hu => (h hu).elim,fun hw => (out hw).elim⟩
  rw [s.signedEdgeCrossing_symm (cutNormalType_coorientation v a S) w u,
    crossingInOut edge.symm hw h, crossingNumber_symm S u w, neg_neg]

/-- The cut giving the essential half-level also supplies an oriented normal
type with nonzero stable intersection on a proper edge line. -/
theorem cutNormalType_essentialForEdgePaths (cut : FiniteCut (liftedGraph v a) S)
    (connected : (liftedGraph v a).Preconnected) : EssentialForEdgePaths v a (cutNormalType v a S) := by
  let _ := graphLocallyFinite v a
  let f := (cutNormalType v a S).signedEdgeCrossing (cutEndpointSign v a S)
  refine ⟨cutEndpointSign v a S,cutNormalType_coorientation v a S,?_⟩
  obtain ⟨line,N,counts⟩ := cut.exists_properLine_crossing connected
  refine ⟨fun u p => ?_,line,1,one_ne_zero,N,fun l r _ hr => ?_⟩
  · exact (walkIntegral_eq_of_potential (cutValue S)
      (fun _ _ adj => cutNormalType_signedEdgeCrossing v a S adj) p).trans (sub_self _)
  · have same : lineIntegral f line l r = intervalCrossingCount S line.atV (.negSucc l) (l+r+1) := by
      unfold lineIntegral intervalCrossingCount
      apply congrArg List.sum
      apply List.map_congr_left
      intro j _
      rcases line.step (Int.negSucc l + j) with eq | adj
      · rw [← eq]
        simp [f,crossingNumber]
      · exact cutNormalType_signedEdgeCrossing v a S adj
    exact same.trans (counts l r hr)

end InitialCut

section Minimizer

variable [SimplyConnectedSpace (Presentation.RegularCover v)]

/-- A finite essential cut yields an oriented normal pattern of least weight
and least hyperbolic length at that weight, with essentiality along edge paths. -/
theorem exists_edgeEssential_hyperbolic_minimizer (m : Marking ev) (hEnd : OneEnded ev)
    (connected : (baseGraph K).Preconnected) {b : V}
    (loops : ∀ t : T, ∃ p : (baseGraph K).Walk b b, walkValue v p = ev t)
    {S : Set (V × Geometry.Schreier.Vertex a)} (cut : FiniteCut (liftedGraph v a) S) :
    ∃ (n : ℕ) (s : NormalType (LiftIncidence v (Geometry.Schreier.Vertex a)) (Fin n)) (p : Positions n),
      EssentialForEdgePaths v a s ∧
      (∀ (m : ℕ) (r : NormalType (LiftIncidence v (Geometry.Schreier.Vertex a)) (Fin m)),
        EssentialForEdgePaths v a r → n ≤ m) ∧
      ∀ (r : NormalType (LiftIncidence v (Geometry.Schreier.Vertex a)) (Fin n)) (q : Positions n),
        EssentialForEdgePaths v a r →
        hyperbolicLength K n ((LiftedCell.incidenceCover v (Geometry.Schreier.Vertex a)).project s) p ≤
          hyperbolicLength K n ((LiftedCell.incidenceCover v (Geometry.Schreier.Vertex a)).project r) q := by
  let _ := cut.finite_crossingEdges.fintype
  let e := (Fintype.equivFin (CutEdge v a S)).symm
  have essential := cutNormalType_essentialForEdgePaths v a S cut
    (liftedGraph_preconnected v a m connected loops)
  exact exists_hyperbolic_minimizer_of_erasable_vertex_components v (Geometry.Schreier.Vertex a)
    (fun _ s => EssentialForEdgePaths v a s) ⟨_,_,essential.reindex v a e⟩
    (canEraseVertexComponents_of_edgeEssential v a m hEnd connected loops)

end Minimizer

end WellNestedWordProblem.AnnulusSplitting.Tracks

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.canEraseVertexComponents_of_edgeEssential
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.exists_edgeEssential_hyperbolic_minimizer
