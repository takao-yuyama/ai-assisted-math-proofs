import WellNestedWordProblem.AnnulusSplitting.PatternPotential
import WNGraphMinimumCut
import Mathlib.Data.Finset.Powerset

/-! An integer potential for an edge-essential normal pattern gives a
threshold cut. Every edge of this cut was used by the original pattern,
with just one midpoint in the cut pattern. Least weight therefore
forces distinct pattern vertices onto distinct edges. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set SimpleGraph WellNestedWordProblem.GraphEnds WNExternal.OpenAI.Polyhedron WellNestedWordProblem.Geometry.NormalPattern NormalType LiftedCell

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusMinimalEmbeddedPattern {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G P : Type} [Fintype V] [DecidableEq V] [Group G]
variable {K : AbstractSimplicialComplex V} {v : Voltage K G} {a : G}
variable {s : NormalType (LiftIncidence v (Geometry.Schreier.Vertex a)) P} {sign : P → V → ℤ}

omit [Fintype V] in
private theorem exists_pattern_vertex_of_crossing_ne_zero {x y : V × Geometry.Schreier.Vertex a}
    (nonzero : s.signedEdgeCrossing sign x y ≠ 0) :
    ∃ p : P, (s.edge p).HasVertex x ∧ (s.edge p).HasVertex y := by
  classical
  by_contra! none
  apply nonzero
  apply finsum_eq_zero_of_forall_eq_zero
  intro p
  have outside : ¬ ((s.edge p).HasVertex x ∧ (s.edge p).HasVertex y ∧ x.1 ≠ y.1) :=
    fun h => none p h.1 h.2.1
  simp [NormalType.pointCrossing,outside]

omit [Fintype V] in
theorem cutEdgeCell_injective (S : Set (V × Geometry.Schreier.Vertex a)) :
    Function.Injective (cutEdgeCell v a S) := by
  intro p q eq
  obtain ⟨left,right⟩ := cutEdgeEnds v a S p
  obtain ⟨q_left,q_right⟩ := cutEdgeEnds v a S q
  have first : q.val.1 = p.val.1 :=
    (eq_end_of_hasVertex left right (eq.symm ▸ q_left) p.property.1.1.ne).resolve_right
      (fun h => p.property.2.2 (h ▸ q.property.2.1))
  have second : q.val.2 = p.val.2 :=
    (eq_end_of_hasVertex left right (eq.symm ▸ q_right) p.property.1.1.ne).resolve_left
      (fun h => q.property.2.2 (h.symm ▸ p.property.2.1))
  exact (Subtype.ext (Prod.ext first second)).symm

/-- A threshold between the two stable values of the potential is a
finite cut, and its edge cells belong to the range of the pattern's
edge assignment. -/
theorem EssentialForEdgePaths.exists_finiteCut_range_edge [Finite P]
    (essential : EssentialForEdgePaths v a s) (connected : (liftedGraph v a).Preconnected) :
    ∃ S : Set (V × Geometry.Schreier.Vertex a), FiniteCut (liftedGraph v a) S ∧
      ∀ p : CutEdge v a S, cutEdgeCell v a S p ∈ Set.range s.edge := by
  obtain ⟨sign,_,zero,line,index,nonzero,N,stable⟩ := essential
  obtain ⟨h,along⟩ := exists_potential_of_zero_periods connected (line.atV 0)
    (s.signedEdgeCrossing sign) (zero _)
  let H : PatternPotential s sign := ⟨h,fun adj => along adj⟩
  have difference (l r : ℕ) (hl : N ≤ l) (hr : N ≤ r) :
      h (line.atV r) - h (line.atV (.negSucc l)) = index := by
    have integral := H.interval_crossings_eq line (.negSucc l) (l + r + 1)
    rw [show Int.negSucc l + ((l + r + 1 : ℕ) : ℤ) = (r : ℤ) by omega] at integral
    exact integral.symm.trans (stable l r hl hr)
  let left := h (line.atV (.negSucc N))
  let right := h (line.atV N)
  have one := difference N N le_rfl le_rfl
  have left_tail (l : ℕ) (hl : N ≤ l) : h (line.atV (.negSucc l)) = left := by
    have eq := difference l N hl le_rfl
    dsimp [left]
    omega
  have right_tail (r : ℕ) (hr : N ≤ r) : h (line.atV r) = right := by
    have eq := difference N r le_rfl hr
    dsimp [right]
    omega
  have tails_ne : left ≠ right := by
    dsimp [left,right]
    omega
  let k := max left right
  let S : Set (V × Geometry.Schreier.Vertex a) := {x | k ≤ h x}
  have detected {x y : V × Geometry.Schreier.Vertex a} (adj : (liftedGraph v a).Adj x y)
      (cross : ¬ (x ∈ S ↔ y ∈ S)) :
      ∃ p : P, (s.edge p).HasVertex x ∧ (s.edge p).HasVertex y := by
    apply exists_pattern_vertex_of_crossing_ne_zero (sign := sign)
    rw [along adj]
    intro same
    have eq : h y = h x := sub_eq_zero.mp same
    apply cross
    change k ≤ h x ↔ k ≤ h y
    rw [eq]
  refine ⟨S,⟨?_,?_,?_⟩,?_⟩
  · rcases lt_or_gt_of_ne tails_ne with lt | gt
    · apply line.infinite_of_positive_tail
      intro r hr
      change k ≤ h (line.atV r)
      rw [right_tail r hr,show k = right from max_eq_right lt.le]
    · apply line.infinite_of_negative_tail
      intro l hl
      change k ≤ h (line.atV (.negSucc l))
      rw [left_tail l hl,show k = left from max_eq_left gt.le]
  · rcases lt_or_gt_of_ne tails_ne with lt | gt
    · apply line.infinite_of_negative_tail
      intro l hl
      change ¬ k ≤ h (line.atV (.negSucc l))
      rw [left_tail l hl,show k = right from max_eq_right lt.le]
      exact lt.not_ge
    · apply line.infinite_of_positive_tail
      intro r hr
      change ¬ k ≤ h (line.atV r)
      rw [right_tail r hr,show k = left from max_eq_left gt.le]
      exact gt.not_ge
  · apply (PatternPotential.finite_edgeEndpoints (s := s)).subset
    rintro x ⟨y,adj,cross⟩
    obtain ⟨p,hx,_⟩ := detected adj cross
    exact ⟨p,hx⟩
  · intro e
    have cross : ¬ (e.val.1 ∈ S ↔ e.val.2 ∈ S) :=
      fun iff => e.property.2.2 (iff.mp e.property.2.1)
    obtain ⟨p,ends⟩ := detected e.property.1 cross
    exact ⟨p,((neighborEquivLink_eq_edge_iff (v := v) (A := Geometry.Schreier.Vertex a)
      e.property.1 (s.edge p)).mpr ends).symm⟩

/-- The edge assignment of a least-weight edge-essential normal pattern
numbers exactly the crossing edges of an essential cut. -/
theorem exists_cut_numbering_of_minimal_weight {n : ℕ}
    {s : NormalType (LiftIncidence v (Geometry.Schreier.Vertex a)) (Fin n)}
    (essential : EssentialForEdgePaths v a s) (connected : (liftedGraph v a).Preconnected)
    (least : ∀ (k : ℕ) (r : NormalType (LiftIncidence v (Geometry.Schreier.Vertex a)) (Fin k)),
      EssentialForEdgePaths v a r → n ≤ k) :
    ∃ S : Set (V × Geometry.Schreier.Vertex a), FiniteCut (liftedGraph v a) S ∧
      ∃ numbering : Fin n ≃ CutEdge v a S, ∀ i, s.edge i = cutEdgeCell v a S (numbering i) := by
  classical
  obtain ⟨S,cut,in_range⟩ := essential.exists_finiteCut_range_edge connected
  let _ := graphLocallyFinite v a
  let _ := cut.finite_crossingEdges.fintype
  let _ : Fintype (Set.range s.edge) := (Set.finite_range s.edge).fintype
  let f (p : CutEdge v a S) : Set.range s.edge := ⟨cutEdgeCell v a S p,in_range p⟩
  have f_injective : Function.Injective f := fun p q same =>
    cutEdgeCell_injective S (congrArg Subtype.val same)
  have bound := Fintype.card_le_of_injective f f_injective
  let e := (Fintype.equivFin (CutEdge v a S)).symm
  have lower := least _ _ ((cutNormalType_essentialForEdgePaths v a S cut connected).reindex v a e)
  have upper := Fintype.card_range_le s.edge
  have card : Fintype.card (Fin n) = Fintype.card (Set.range s.edge) := by
    rw [Fintype.card_fin] at upper ⊢
    exact le_antisymm (lower.trans bound) upper
  let g (p : Fin n) : Set.range s.edge := ⟨s.edge p,Set.mem_range_self p⟩
  have surj : Function.Surjective g := by
    rintro ⟨_,p,rfl⟩
    exact ⟨p,rfl⟩
  have cut_card : Fintype.card (CutEdge v a S) = Fintype.card (Set.range s.edge) :=
    le_antisymm bound ((by simpa only [Fintype.card_fin] using upper :
      Fintype.card (Set.range s.edge) ≤ n).trans lower)
  let cutMap := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨f_injective,cut_card⟩)
  let patternMap := Equiv.ofBijective g ((Fintype.bijective_iff_surjective_and_card g).mpr ⟨surj,card⟩)
  refine ⟨S,cut,patternMap.trans cutMap.symm,fun i => ?_⟩
  exact congrArg (fun p : Set.range s.edge => p.val) (cutMap.apply_symm_apply (patternMap i)).symm

/-- The cut numbering can be taken for a cut whose two induced graphs
are preconnected. Its number of crossing edges is minimal among finite
cuts of the lifted graph. -/
theorem exists_connected_cut_numbering_of_minimal_weight {n : ℕ}
    {s : NormalType (LiftIncidence v (Geometry.Schreier.Vertex a)) (Fin n)}
    (essential : EssentialForEdgePaths v a s) (connected : (liftedGraph v a).Preconnected)
    (least : ∀ (k : ℕ) (r : NormalType (LiftIncidence v (Geometry.Schreier.Vertex a)) (Fin k)),
      EssentialForEdgePaths v a r → n ≤ k) :
    ∃ S : Set (V × Geometry.Schreier.Vertex a), FiniteCut (liftedGraph v a) S ∧
      ((liftedGraph v a).induce S).Preconnected ∧ ((liftedGraph v a).induce Sᶜ).Preconnected ∧
      ∃ numbering : Fin n ≃ CutEdge v a S, ∀ i, s.edge i = cutEdgeCell v a S (numbering i) := by
  obtain ⟨S,cut,numbering,edges⟩ := exists_cut_numbering_of_minimal_weight essential connected least
  let _ := graphLocallyFinite v a
  have sides := cut.preconnected_sides_of_minimum connected (fun T cut_T => by
    let _ := cut_T.finite_crossingEdges.fintype
    let number_T := (Fintype.equivFin (CutEdge v a T)).symm
    have bound := least _ _ ((cutNormalType_essentialForEdgePaths v a T cut_T connected).reindex v a number_T)
    calc
      (crossingEdges (liftedGraph v a) S).ncard = n :=
        (Nat.card_congr numbering).symm.trans (by simp)
      _ ≤ Fintype.card (CutEdge v a T) := bound
      _ = (crossingEdges (liftedGraph v a) T).ncard := Nat.card_eq_fintype_card.symm)
  exact ⟨S,cut,sides.1,sides.2,numbering,edges⟩

/-- Any edge-essential normal pattern of least weight uses each lifted
edge at most once. -/
theorem edge_injective_of_minimal_weight {n : ℕ}
    {s : NormalType (LiftIncidence v (Geometry.Schreier.Vertex a)) (Fin n)}
    (essential : EssentialForEdgePaths v a s) (connected : (liftedGraph v a).Preconnected)
    (least : ∀ (k : ℕ) (r : NormalType (LiftIncidence v (Geometry.Schreier.Vertex a)) (Fin k)),
      EssentialForEdgePaths v a r → n ≤ k) : Function.Injective s.edge := by
  obtain ⟨S,_,numbering,edges⟩ := exists_cut_numbering_of_minimal_weight essential connected least
  intro i j same
  rw [edges i,edges j] at same
  exact numbering.injective (cutEdgeCell_injective S same)

omit [Fintype V] in
/-- A connected midpoint graph gives a connected arc graph for a normal
pattern whose vertices number the cut edges. The unique partner in a
mixed triangle is forced by the two crossed edges. -/
theorem preconnected_arcGraph_of_cut_numbering {S : Set (V × Geometry.Schreier.Vertex a)}
    (numbering : P ≃ CutEdge v a S) (edge_eq : ∀ i, s.edge i = cutEdgeCell v a S (numbering i))
    (connected : (midpointGraph v a S).Preconnected) : s.arcGraph.Preconnected := by
  let f : midpointGraph v a S →g s.arcGraph :=
    { toFun := numbering.symm
      map_rel' := by
        intro p q adj
        obtain ⟨face,hp,hq⟩ := exists_common_face_of_midpoint_adj v a S adj
        let i := numbering.symm p
        let j := numbering.symm q
        have eq_i : s.edge i = cutEdgeCell v a S p := by rw [edge_eq,Equiv.apply_symm_apply]
        let g : Germ (LiftIncidence v (Geometry.Schreier.Vertex a)) s.edge := ⟨(i,face),eq_i.symm ▸ hp⟩
        have mate := s.other_incidence g
        rw [edge_eq] at mate
        have different : numbering (s.other g).vertex ≠ p := by
          intro same
          exact s.other_edge g ((edge_eq _).trans ((congrArg (cutEdgeCell v a S) same).trans eq_i.symm))
        have mate_eq := cutEdge_unique_other v a S hp hq mate adj.ne.symm different
        exact ⟨g,rfl,numbering.injective (mate_eq.symm.trans (numbering.apply_symm_apply q).symm)⟩ }
  exact connected.map f numbering.symm.surjective

omit [Fintype V] in
/-- Distinct arcs in the same triangle would use four distinct sides when
the pattern uses each lifted edge at most once. -/
theorem unique_arc_in_face_of_edge_injective (injective : Function.Injective s.edge)
    {g h : Germ (LiftIncidence v (Geometry.Schreier.Vertex a)) s.edge} (face : h.face = g.face) :
    h = g ∨ h = s.other g := by
  classical
  by_contra mismatch
  let sides := g.face.base.val.powersetCard 2
  let side (t : Germ (LiftIncidence v (Geometry.Schreier.Vertex a)) s.edge) := (s.edge t.vertex).base.val
  have member {t : Germ (LiftIncidence v (Geometry.Schreier.Vertex a)) s.edge} (eq : t.face = g.face) :
      side t ∈ sides :=
    Finset.mem_powersetCard.mpr ⟨(eq ▸ t.property : (s.edge t.vertex).Incidence g.face).base_subset,
      (s.edge t.vertex).base.property.2⟩
  have sameGerm {t u : Germ (LiftIncidence v (Geometry.Schreier.Vertex a)) s.edge}
      (tf : t.face = g.face) (uf : u.face = g.face) (eq : side t = side u) : t = u :=
    Subtype.ext (Prod.ext (injective (eq_of_same_base_incident (by decide)
      (tf ▸ t.property : (s.edge t.vertex).Incidence g.face)
      (uf ▸ u.property : (s.edge u.vertex).Incidence g.face) (Subtype.ext eq))) (tf.trans uf.symm))
  have gf := s.other_face g
  have hf := (s.other_face h).trans face
  have hg : h ≠ g := fun eq => mismatch (Or.inl eq)
  have hm : h ≠ s.other g := fun eq => mismatch (Or.inr eq)
  have d₁ : side g ≠ side (s.other g) := fun e => s.other_ne g (sameGerm rfl gf e).symm
  have d₂ : side g ≠ side h := fun e => hg (sameGerm rfl face e).symm
  have d₃ : side g ≠ side (s.other h) := by
    intro eq
    have eq' := congrArg s.other (sameGerm hf rfl eq.symm)
    exact hm ((s.other_other h).symm.trans eq')
  have d₄ : side (s.other g) ≠ side h := fun e => hm (sameGerm gf face e).symm
  have d₅ : side (s.other g) ≠ side (s.other h) := by
    intro eq
    have eq' := congrArg s.other (sameGerm hf gf eq.symm)
    exact hg ((s.other_other h).symm.trans (eq'.trans (s.other_other g)))
  have d₆ : side h ≠ side (s.other h) := fun e => s.other_ne h (sameGerm face hf e).symm
  let four : Finset (Finset V) := {side g,side (s.other g),side h,side (s.other h)}
  have sub : four ⊆ sides := Finset.insert_subset_iff.mpr ⟨member rfl,
    Finset.insert_subset_iff.mpr ⟨member gf,Finset.insert_subset_iff.mpr ⟨member face,
      Finset.singleton_subset_iff.mpr (member hf)⟩⟩⟩
  have countFour : four.card = 4 := by
    have out₁ : side g ∉ ({side (s.other g),side h,side (s.other h)} : Finset (Finset V)) := by
      simp [d₁,d₂,d₃]
    have out₂ : side (s.other g) ∉ ({side h,side (s.other h)} : Finset (Finset V)) := by
      simp [d₄,d₅]
    simp only [four,Finset.card_insert_of_notMem out₁,Finset.card_insert_of_notMem out₂,Finset.card_pair d₆]
  have countSides : sides.card = 3 := by
    rw [Finset.card_powersetCard, g.face.base.property.2]
    decide
  have bound := Finset.card_le_card sub
  rw [countFour,countSides] at bound
  omega

/-- There is at most one undirected arc of a least-weight edge-essential
pattern in each lifted triangle. -/
theorem unique_arc_in_face_of_minimal_weight {n : ℕ}
    {s : NormalType (LiftIncidence v (Geometry.Schreier.Vertex a)) (Fin n)}
    (essential : EssentialForEdgePaths v a s) (connected : (liftedGraph v a).Preconnected)
    (least : ∀ (k : ℕ) (r : NormalType (LiftIncidence v (Geometry.Schreier.Vertex a)) (Fin k)),
      EssentialForEdgePaths v a r → n ≤ k)
    {g h : Germ (LiftIncidence v (Geometry.Schreier.Vertex a)) s.edge} (face : h.face = g.face) :
    h = g ∨ h = s.other g :=
  unique_arc_in_face_of_edge_injective (edge_injective_of_minimal_weight essential connected least) face

private theorem realizeVertex_injective (injective : Function.Injective s.edge) (p : P → EdgePosition) :
    Function.Injective (s.realizeVertex p) := by
  intro r t eq
  have base : (s.edge r).base = (s.edge t).base := by
    apply Subtype.ext
    ext i
    rw [← (s.realizeVertex_support p r i),eq,s.realizeVertex_support]
  let i := edgeFirst (s.edge r).base
  have hi : i.val ∈ (s.edge t).base.val := base ▸ i.property
  have sheet_r : v.sheetAt (s.realizeVertex p r) i.val = (s.edge r).sheet i :=
    (s.edge r).sheetAt_realization (by decide) _ i
  have sheet_t : v.sheetAt (s.realizeVertex p t) i.val = (s.edge t).sheet ⟨i.val,hi⟩ :=
    (s.edge t).sheetAt_realization (by decide) _ ⟨i.val,hi⟩
  rw [eq,sheet_t] at sheet_r
  exact injective (eq_of_base_and_sheet base i.property hi sheet_r.symm)

private theorem interior_ne_realizeVertex (p : P → EdgePosition)
    (g : Germ (LiftIncidence v (Geometry.Schreier.Vertex a)) s.edge) (r : P) {t : unitInterval}
    (inside : t.val ∈ Ioo 0 1) : s.realizeArc p g t ≠ s.realizeVertex p r := by
  intro hit
  have support : g.face.base.val = (s.edge r).base.val := by
    ext i
    rw [← (s.realizeArc_support p g t inside i),hit,s.realizeVertex_support p r i]
  have size := congrArg Finset.card support
  rw [g.face.base.property.2,(s.edge r).base.property.2] at size
  omega

private theorem face_eq_of_interior_hit (p : P → EdgePosition)
    {g h : Germ (LiftIncidence v (Geometry.Schreier.Vertex a)) s.edge} {t u : unitInterval}
    (ht : t.val ∈ Ioo 0 1) (hu : u.val ∈ Ioo 0 1)
    (hit : s.realizeArc p g t = s.realizeArc p h u) : g.face = h.face := by
  have base : g.face.base = h.face.base := by
    apply Subtype.ext
    ext i
    rw [← (s.realizeArc_support p g t ht i),hit,s.realizeArc_support p h u hu i]
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < g.face.base.val.card by
    rw [g.face.base.property.2]; decide)
  have hj : i ∈ h.face.base.val := base ▸ hi
  have sheet := s.realizeArc_sheetAt p g t ⟨i,hi⟩
  rw [hit,s.realizeArc_sheetAt p h u ⟨i,hj⟩] at sheet
  exact eq_of_base_and_sheet base hi hj sheet.symm

/-- Facewise embedding conditions for the realized vertices and arcs.
The two germs of one arc name the same unoriented arc. -/
structure EmbeddedInFaces (s : NormalType (LiftIncidence v (Geometry.Schreier.Vertex a)) P)
    (p : P → EdgePosition) : Prop where
  vertices : Function.Injective (s.realizeVertex p)
  arcs (g : Germ (LiftIncidence v (Geometry.Schreier.Vertex a)) s.edge) : Function.Injective (s.realizeArc p g)
  interior_ne_vertex (g : Germ (LiftIncidence v (Geometry.Schreier.Vertex a)) s.edge) (r : P)
    {t : unitInterval} (inside : t.val ∈ Ioo 0 1) : s.realizeArc p g t ≠ s.realizeVertex p r
  interiors {g h : Germ (LiftIncidence v (Geometry.Schreier.Vertex a)) s.edge} {t u : unitInterval}
    (ht : t.val ∈ Ioo 0 1) (hu : u.val ∈ Ioo 0 1)
    (hit : s.realizeArc p g t = s.realizeArc p h u) : h = g ∨ h = s.other g

theorem embeddedInFaces_of_edge_injective (p : P → EdgePosition)
    (injective : Function.Injective s.edge) : EmbeddedInFaces s p := by
  refine ⟨realizeVertex_injective injective p,s.realizeArc_injective p,interior_ne_realizeVertex p,?_⟩
  intro g h t u ht hu hit
  exact unique_arc_in_face_of_edge_injective injective (face_eq_of_interior_hit p ht hu hit).symm

/-- A least-weight pattern satisfies the facewise embedding conditions
at any choice of open-edge positions. -/
theorem embeddedInFaces_of_minimal_weight {n : ℕ}
    {s : NormalType (LiftIncidence v (Geometry.Schreier.Vertex a)) (Fin n)} (p : Positions n)
    (essential : EssentialForEdgePaths v a s) (connected : (liftedGraph v a).Preconnected)
    (least : ∀ (k : ℕ) (r : NormalType (LiftIncidence v (Geometry.Schreier.Vertex a)) (Fin k)),
      EssentialForEdgePaths v a r → n ≤ k) : EmbeddedInFaces s p :=
  embeddedInFaces_of_edge_injective p (edge_injective_of_minimal_weight essential connected least)

end WellNestedWordProblem.AnnulusSplitting.Tracks
