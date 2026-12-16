import WellNestedWordProblem.AnnulusSplitting.CutStationarity

/-! First variation at a common endpoint of two cuts. The intersection
cut runs from that endpoint to the first of the two opposite endpoints
in the boundary order from the inside vertex to the outside vertex. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set WellNestedWordProblem.Geometry.NormalPattern WellNestedWordProblem.GraphEnds WNExternal.OpenAI.Polyhedron
open WellNestedWordProblem.Geometry.NormalPattern.IdealTriangle
open scoped BigOperators

noncomputable section

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusCutContact {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G : Type} [DecidableEq V] [Group G] {K : AbstractSimplicialComplex V}
variable (v : Voltage K G) (a : G) {A B S : Set (V × Geometry.Schreier.Vertex a)}

/-- Two cuts have the same endpoint on the same oriented lifted edge. -/
def cutEdgesCoincide (pA : CutEdge v a A → EdgePosition) (pB : CutEdge v a B → EdgePosition)
    (eA : CutEdge v a A) (eB : CutEdge v a B) : Prop :=
  eA.val = eB.val ∧ pA eA = pB eB

theorem cutEdgesCoincide_symm {pA : CutEdge v a A → EdgePosition} {pB : CutEdge v a B → EdgePosition}
    {eA : CutEdge v a A} {eB : CutEdge v a B} (h : cutEdgesCoincide v a pA pB eA eB) :
    cutEdgesCoincide v a pB pA eB eA := ⟨h.1.symm,h.2.symm⟩

def cutFaceVariation (p : CutEdge v a S → EdgePosition) (e : CutEdge v a S)
    (f : CoverCell v a 3) (s : ℝ) : ℝ :=
  deriv (fun t => cutFaceLength v a S (moveCutEndpoint v a p e t) f) s

private theorem intersectionPosition_both (pA : CutEdge v a A → EdgePosition)
    (pB : CutEdge v a B → EdgePosition) (eI : CutEdge v a (A ∩ B))
    (eA : CutEdge v a A) (eB : CutEdge v a B) (sameA : eA.val = eI.val) (sameB : eB.val = eI.val) :
    intersectionPositions pA pB eI = min (pA eA) (pB eB) := by
  have left : eI.val ∈ crossingEdges (liftedGraph v a) A := sameA ▸ eA.property
  have right : eI.val ∈ crossingEdges (liftedGraph v a) B := sameB ▸ eB.property
  exact (mergeCutPositions_both pA pB min _ eI left right).trans
    (congrArg₂ min (congrArg pA (Subtype.ext sameA.symm)) (congrArg pB (Subtype.ext sameB.symm)))

private theorem variation_at_min {P : Type*} [LinearOrder P] {F : P → ℝ}
    (strict : StrictAnti F) (x y : P) : F (min x y) = max (F x) (F y) := by
  rcases le_total x y with xy | yx
  · rw [min_eq_left xy,max_eq_left (strict.antitone xy)]
  · rw [min_eq_right yx,max_eq_right (strict.antitone yx)]

/-- At a shared directed edge the intersection's variation is the
larger of the two variations. Equal variations force the two other
endpoints to coincide. -/
theorem cutFaceVariation_shared_edge_comparison (pA : CutEdge v a A → EdgePosition)
    (pB : CutEdge v a B → EdgePosition) {f : CoverCell v a 3} {i j k : f.base.val}
    (iA : liftedCellVertex v a f i ∈ A) (iB : liftedCellVertex v a f i ∈ B)
    (jA : liftedCellVertex v a f j ∉ A) (jB : liftedCellVertex v a f j ∉ B)
    (ik : i ≠ k) (jk : j ≠ k) (s : ℝ) :
    let eA := faceCrossingEdge v a A iA jA
    let eB := faceCrossingEdge v a B iB jB
    let eI := faceCrossingEdge v a (A ∩ B) (And.intro iA iB) (fun h => jA h.1)
    let variationA := cutFaceVariation v a pA eA f s
    let variationB := cutFaceVariation v a pB eB f s
    let inter := cutFaceVariation v a (intersectionPositions pA pB) eI f s
    inter = max variationA variationB ∧
      (variationA = variationB → ∃ (dA : CutEdge v a A) (dB : CutEdge v a B),
        (cutEdgeCell v a A dA).Incidence f ∧ (cutEdgeCell v a B dB).Incidence f ∧
        dA ≠ eA ∧ dB ≠ eB ∧ cutEdgesCoincide v a pA pB dA dB) := by
  classical
  dsimp only
  let c := triangleCorners f.base
  have uv : c i ≠ c j := fun eq => jA (c.injective eq ▸ iA)
  have uw : c i ≠ c k := fun eq => ik (c.injective eq)
  have wv : c k ≠ c j := fun eq => jk (c.injective eq).symm
  let L (x : EdgePosition) := deriv (movingChordLength uv ((DirectedSide.between (c i) (c k) uw).point x)) s
  let R (x : EdgePosition) := deriv (movingChordLength uv ((DirectedSide.between (c k) (c j) wv).point x)) s
  have order : StrictAnti L ∧ StrictAnti R ∧ ∀ x y, R y < L x :=
    (directed_firstVariation uv uw wv s).2.2
  have variationLeft {C : Set (V × Geometry.Schreier.Vertex a)} (p : CutEdge v a C → EdgePosition)
      (hi : liftedCellVertex v a f i ∈ C) (hj : liftedCellVertex v a f j ∉ C)
      (hk : liftedCellVertex v a f k ∉ C) :
      cutFaceVariation v a p (faceCrossingEdge v a C hi hj) f s =
        L (p (faceCrossingEdge v a C hi hk)) := by
    unfold cutFaceVariation
    rw [cutFaceLength_moveCutEndpoint_eq_movingChordLength v a p hi hj hi hk
      (fun eq => jk (congrArg Prod.snd eq))]
    rfl
  have variationRight {C : Set (V × Geometry.Schreier.Vertex a)} (p : CutEdge v a C → EdgePosition)
      (hi : liftedCellVertex v a f i ∈ C) (hj : liftedCellVertex v a f j ∉ C)
      (hk : liftedCellVertex v a f k ∈ C) :
      cutFaceVariation v a p (faceCrossingEdge v a C hi hj) f s =
        R (p (faceCrossingEdge v a C hk hj)) := by
    unfold cutFaceVariation
    rw [cutFaceLength_moveCutEndpoint_eq_movingChordLength v a p hi hj hk hj
      (fun eq => ik (congrArg Prod.fst eq))]
    rfl
  have iI : liftedCellVertex v a f i ∈ A ∩ B := ⟨iA,iB⟩
  have jI : liftedCellVertex v a f j ∉ A ∩ B := fun h => jA h.1
  have partners {x y : f.base.val}
      (xA : liftedCellVertex v a f x ∈ A) (xB : liftedCellVertex v a f x ∈ B)
      (yA : liftedCellVertex v a f y ∉ A) (yB : liftedCellVertex v a f y ∉ B)
      (different : (x,y) ≠ (i,j))
      (positions : pA (faceCrossingEdge v a A xA yA) = pB (faceCrossingEdge v a B xB yB)) :
      ∃ (dA : CutEdge v a A) (dB : CutEdge v a B),
        (cutEdgeCell v a A dA).Incidence f ∧ (cutEdgeCell v a B dB).Incidence f ∧
        dA ≠ faceCrossingEdge v a A iA jA ∧ dB ≠ faceCrossingEdge v a B iB jB ∧
        cutEdgesCoincide v a pA pB dA dB := by
    have distinct {C : Set (V × Geometry.Schreier.Vertex a)}
        (xC : liftedCellVertex v a f x ∈ C) (yC : liftedCellVertex v a f y ∉ C)
        (iC : liftedCellVertex v a f i ∈ C) (jC : liftedCellVertex v a f j ∉ C) :
        faceCrossingEdge v a C xC yC ≠ faceCrossingEdge v a C iC jC := by
      intro eq
      have endpoints := congrArg Subtype.val eq
      exact different (Prod.ext (Subtype.ext (congrArg (fun pair => pair.1.1) endpoints))
        (Subtype.ext (congrArg (fun pair => pair.2.1) endpoints)))
    exact ⟨faceCrossingEdge v a A xA yA,faceCrossingEdge v a B xB yB,
      faceCrossingEdge_incident v a A xA yA,faceCrossingEdge_incident v a B xB yB,
      distinct xA yA iA jA,distinct xB yB iB jB,⟨rfl,positions⟩⟩
  by_cases kA : liftedCellVertex v a f k ∈ A
  · by_cases kB : liftedCellVertex v a f k ∈ B
    · have kI : liftedCellVertex v a f k ∈ A ∩ B := ⟨kA,kB⟩
      have position := intersectionPosition_both v a pA pB (faceCrossingEdge v a (A ∩ B) kI jI)
        (faceCrossingEdge v a A kA jA) (faceCrossingEdge v a B kB jB) rfl rfl
      rw [variationRight pA iA jA kA,variationRight pB iB jB kB,
        variationRight (intersectionPositions pA pB) iI jI kI,position]
      have eq := variation_at_min order.2.1
        (pA (faceCrossingEdge v a A kA jA)) (pB (faceCrossingEdge v a B kB jB))
      exact ⟨eq,fun h => partners kA kB jA jB (fun hit => ik (congrArg Prod.fst hit).symm)
        (order.2.1.injective h)⟩
    · have kI : liftedCellVertex v a f k ∉ A ∩ B := fun h => kB h.2
      have position : intersectionPositions pA pB (faceCrossingEdge v a (A ∩ B) iI kI) =
          pB (faceCrossingEdge v a B iB kB) :=
        mergeCutPositions_right pA pB min crossingEdges_inter_subset (faceCrossingEdge v a (A ∩ B) iI kI)
          (fun h => h.2.2 kA)
          (faceCrossingEdge v a B iB kB).property
      rw [variationRight pA iA jA kA,variationLeft pB iB jB kB,
        variationLeft (intersectionPositions pA pB) iI jI kI,position]
      have lt := order.2.2 (pB (faceCrossingEdge v a B iB kB)) (pA (faceCrossingEdge v a A kA jA))
      exact ⟨(max_eq_right lt.le).symm,fun same => (lt.ne same).elim⟩
  · by_cases kB : liftedCellVertex v a f k ∈ B
    · have kI : liftedCellVertex v a f k ∉ A ∩ B := fun h => kA h.1
      have position : intersectionPositions pA pB (faceCrossingEdge v a (A ∩ B) iI kI) =
          pA (faceCrossingEdge v a A iA kA) :=
        mergeCutPositions_left pA pB min crossingEdges_inter_subset (faceCrossingEdge v a (A ∩ B) iI kI)
          (faceCrossingEdge v a A iA kA).property
          (fun h => h.2.2 kB)
      rw [variationLeft pA iA jA kA,variationRight pB iB jB kB,
        variationLeft (intersectionPositions pA pB) iI jI kI,position]
      have lt := order.2.2 (pA (faceCrossingEdge v a A iA kA)) (pB (faceCrossingEdge v a B kB jB))
      exact ⟨(max_eq_left lt.le).symm,fun same => (lt.ne same.symm).elim⟩
    · have kI : liftedCellVertex v a f k ∉ A ∩ B := fun h => kA h.1
      have position := intersectionPosition_both v a pA pB (faceCrossingEdge v a (A ∩ B) iI kI)
        (faceCrossingEdge v a A iA kA) (faceCrossingEdge v a B iB kB) rfl rfl
      rw [variationLeft pA iA jA kA,variationLeft pB iB jB kB,
        variationLeft (intersectionPositions pA pB) iI jI kI,position]
      have eq := variation_at_min order.1
        (pA (faceCrossingEdge v a A iA kA)) (pB (faceCrossingEdge v a B iB kB))
      exact ⟨eq,fun h => partners iA iB kA kB (fun hit => jk (congrArg Prod.snd hit).symm)
        (order.1.injective h)⟩

/-- At a common edge the two first variations sum to at most twice the
intersection's variation. Equality forces agreement at the other
crossed edge of the triangle. -/
theorem cutFaceVariation_intersection_at_shared_edge (pA : CutEdge v a A → EdgePosition)
    (pB : CutEdge v a B → EdgePosition) {f : CoverCell v a 3} {i j k : f.base.val}
    (iA : liftedCellVertex v a f i ∈ A) (iB : liftedCellVertex v a f i ∈ B)
    (jA : liftedCellVertex v a f j ∉ A) (jB : liftedCellVertex v a f j ∉ B)
    (ik : i ≠ k) (jk : j ≠ k) (s : ℝ) :
    let eA := faceCrossingEdge v a A iA jA
    let eB := faceCrossingEdge v a B iB jB
    let eI := faceCrossingEdge v a (A ∩ B) (And.intro iA iB) (fun h => jA h.1)
    let sum := cutFaceVariation v a pA eA f s + cutFaceVariation v a pB eB f s
    let inter := cutFaceVariation v a (intersectionPositions pA pB) eI f s
    sum ≤ inter + inter ∧
      (sum = inter + inter → ∃ (dA : CutEdge v a A) (dB : CutEdge v a B),
        (cutEdgeCell v a A dA).Incidence f ∧ (cutEdgeCell v a B dB).Incidence f ∧
        dA ≠ eA ∧ dB ≠ eB ∧ cutEdgesCoincide v a pA pB dA dB) := by
  dsimp only
  obtain ⟨inter,partners⟩ := cutFaceVariation_shared_edge_comparison v a pA pB iA iB jA jB ik jk s
  rw [inter]
  have left := le_max_left (cutFaceVariation v a pA (faceCrossingEdge v a A iA jA) f s)
    (cutFaceVariation v a pB (faceCrossingEdge v a B iB jB) f s)
  have right := le_max_right (cutFaceVariation v a pA (faceCrossingEdge v a A iA jA) f s)
    (cutFaceVariation v a pB (faceCrossingEdge v a B iB jB) f s)
  refine ⟨add_le_add left right,fun h => partners ?_⟩
  linarith

variable [Fintype V]

theorem ShortestCut.exists_intersection (mA : ShortestCut v a A) (mB : ShortestCut v a B)
    (same : FiniteDifference A B) :
    ∃ mI : ShortestCut v a (A ∩ B), mI.positions = intersectionPositions mA.positions mB.positions := by
  obtain ⟨cutI,_,weight,_,len,_,_⟩ := cutTotalLength_uncross_minimizers v a mA.cut mB.cut same
    mA.positions mB.positions mA.weight mB.weight mA.shortest mB.shortest
  refine ⟨⟨cutI,intersectionPositions mA.positions mB.positions,?_,?_⟩,rfl⟩
  · intro T cutT
    rw [weight]
    exact mA.weight T cutT
  · intro T cutT posT equalWeight
    rw [len]
    exact mA.shortest T cutT posT (equalWeight.trans weight)

/-- At a common endpoint of two aligned shortest cuts, all incident
triangles have the same second endpoint in the two cuts. -/
theorem ShortestCut.same_partner_at_common_endpoint (mA : ShortestCut v a A) (mB : ShortestCut v a B)
    (same : FiniteDifference A B) {eA : CutEdge v a A} {eB : CutEdge v a B}
    (agrees : cutEdgesCoincide v a mA.positions mB.positions eA eB)
    {f : CoverCell v a 3} (incident : (cutEdgeCell v a A eA).Incidence f) :
    ∃ (dA : CutEdge v a A) (dB : CutEdge v a B),
      (cutEdgeCell v a A dA).Incidence f ∧ (cutEdgeCell v a B dB).Incidence f ∧
      dA ≠ eA ∧ dB ≠ eB ∧ cutEdgesCoincide v a mA.positions mB.positions dA dB := by
  obtain ⟨mI,posI⟩ := ShortestCut.exists_intersection v a mA mB same
  have eB_in : eA.val ∈ crossingEdges (liftedGraph v a) B := agrees.1.symm ▸ eB.property
  let eI : CutEdge v a (A ∩ B) :=
    ⟨eA.val,eA.property.1,⟨eA.property.2.1,eB_in.2.1⟩,fun h => eA.property.2.2 h.1⟩
  have valI : mI.positions eI = mA.positions eA := by
    rw [posI,intersectionPosition_both v a mA.positions mB.positions eI eA eB rfl agrees.1.symm,
      ← agrees.2,min_self]
  let s := sideCoordinate (mA.positions eA)
  let faces := cutEdgeFaces v a mA.cut eA
  let DA := fun g => cutFaceVariation v a mA.positions eA g s
  let DB := fun g => cutFaceVariation v a mB.positions eB g s
  let DI := fun g => cutFaceVariation v a mI.positions eI g s
  have zeroA : ∑ g ∈ faces, DA g = 0 := ShortestCut.stationary_at_edge v a mA eA
  have zeroB : ∑ g ∈ faces, DB g = 0 := by
    have h := ShortestCut.stationary_at_edge v a mB eB
    rw [← cutEdgeFaces_congr v a mA.cut mB.cut eA eB agrees.1,← agrees.2] at h
    exact h
  have zeroI : ∑ g ∈ faces, DI g = 0 := by
    have h := ShortestCut.stationary_at_edge v a mI eI
    rw [← cutEdgeFaces_congr v a mA.cut mI.cut eA eI rfl,valI] at h
    exact h
  have compare (g : CoverCell v a 3) (member : g ∈ faces) :
      DA g + DB g ≤ DI g + DI g ∧
        (DA g + DB g = DI g + DI g → ∃ (dA : CutEdge v a A) (dB : CutEdge v a B),
          (cutEdgeCell v a A dA).Incidence g ∧ (cutEdgeCell v a B dB).Incidence g ∧
          dA ≠ eA ∧ dB ≠ eB ∧ cutEdgesCoincide v a mA.positions mB.positions dA dB) := by
    have hg := (mem_cutEdgeFaces_iff v a mA.cut eA g).mp member
    obtain ⟨i,j,hi,hj⟩ := (cutEdgeCell_incident_iff v a A).mp hg
    have iA := hi.symm ▸ eA.property.2.1
    have iB := hi.symm ▸ eB_in.2.1
    have jA := hj.symm ▸ eA.property.2.2
    have jB := hj.symm ▸ eB_in.2.2
    have different : i ≠ j := fun eq => jA (eq ▸ iA)
    obtain ⟨k,ik,jk⟩ := exists_third_vertex v a g different
    have edgeA : faceCrossingEdge v a A iA jA = eA := Subtype.ext (Prod.ext hi hj)
    have edgeB : faceCrossingEdge v a B iB jB = eB := Subtype.ext ((Prod.ext hi hj).trans agrees.1)
    have edgeI : faceCrossingEdge v a (A ∩ B) (And.intro iA iB) (fun h => jA h.1) = eI :=
      Subtype.ext (Prod.ext hi hj)
    simpa only [edgeA,edgeB,edgeI,DA,DB,DI,posI] using
      cutFaceVariation_intersection_at_shared_edge v a mA.positions mB.positions iA iB jA jB ik jk s
  have mem := (mem_cutEdgeFaces_iff v a mA.cut eA f).mpr incident
  have equal : DA f + DB f = DI f + DI f := by
    apply le_antisymm (compare f mem).1
    by_contra! lt
    have strictly := Finset.sum_lt_sum (fun g hg => (compare g hg).1) ⟨f,mem,lt⟩
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,zeroA,zeroB,zeroI] at strictly
    exact (lt_irrefl _ strictly)
  exact (compare f mem).2 equal

/-- Agreement at a single endpoint persists along every normal arc in
the connected component of that endpoint. -/
theorem ShortestCut.coincides_on_arc_component (mA : ShortestCut v a A) (mB : ShortestCut v a B)
    (same : FiniteDifference A B) {eA : CutEdge v a A} {eB : CutEdge v a B}
    (agrees : cutEdgesCoincide v a mA.positions mB.positions eA eB)
    {dA : CutEdge v a A} (reachable : (cutNormalType v a A).arcGraph.Reachable eA dA) :
    ∃ dB, cutEdgesCoincide v a mA.positions mB.positions dA dB := by
  apply (cutNormalType v a A).propagate_on_component reachable ⟨eB,agrees⟩
  intro g
  rintro ⟨pB,agree⟩
  obtain ⟨qA,qB,incA,_,different,_,matched⟩ :=
    ShortestCut.same_partner_at_common_endpoint v a mA mB same agree g.property
  let h := (cutNormalType v a A).other g
  have hNe : h.vertex ≠ g.vertex := fun eq =>
    (cutNormalType v a A).other_edge g (congrArg (cutEdgeCell v a A) eq)
  have other : qA = h.vertex := cutEdge_unique_other v a A g.property incA
    ((cutNormalType v a A).other_incidence g) different hNe
  exact ⟨qB,other ▸ matched⟩

private theorem cut_eq_of_same_crossingEdges {X : Type} {D : SimpleGraph X}
    {A B : Set X} (connected : D.Preconnected) (crossing : crossingEdges D A = crossingEdges D B)
    {x : X} (agree : x ∈ A ↔ x ∈ B) : A = B := by
  have step {u w : X} (adj : D.Adj u w) (start : u ∈ A ↔ u ∈ B) : w ∈ A ↔ w ∈ B := by
    have forward : (u,w) ∈ crossingEdges D A ↔ (u,w) ∈ crossingEdges D B := by rw [crossing]
    have reverse : (w,u) ∈ crossingEdges D A ↔ (w,u) ∈ crossingEdges D B := by rw [crossing]
    change (D.Adj u w ∧ u ∈ A ∧ w ∉ A) ↔ (D.Adj u w ∧ u ∈ B ∧ w ∉ B) at forward
    change (D.Adj w u ∧ w ∈ A ∧ u ∉ A) ↔ (D.Adj w u ∧ w ∈ B ∧ u ∉ B) at reverse
    have backward := adj.symm
    tauto
  have along {u w : X} (walk : D.Walk u w) : (u ∈ A ↔ u ∈ B) → (w ∈ A ↔ w ∈ B) := by
    induction walk with
    | nil => exact id
    | cons adj _ ih => exact fun start => ih (step adj start)
  ext y
  obtain ⟨walk⟩ := connected x y
  exact along walk agree

/-- Connected, aligned shortest cuts agreeing at one endpoint have
identical oriented shores and identical arclength coordinates. -/
theorem ShortestCut.eq_of_common_endpoint (mA : ShortestCut v a A) (mB : ShortestCut v a B)
    (same : FiniteDifference A B) (connected : (liftedGraph v a).Preconnected)
    (arcsA : (cutNormalType v a A).arcGraph.Preconnected)
    (arcsB : (cutNormalType v a B).arcGraph.Preconnected)
    {eA : CutEdge v a A} {eB : CutEdge v a B}
    (agree : cutEdgesCoincide v a mA.positions mB.positions eA eB) :
    ∃ h : A = B, ∀ d : CutEdge v a A, mA.positions d = mB.positions (h ▸ d) := by
  have forward (d : CutEdge v a A) : ∃ e, cutEdgesCoincide v a mA.positions mB.positions d e :=
    ShortestCut.coincides_on_arc_component v a mA mB same agree (arcsA eA d)
  have backward (e : CutEdge v a B) : ∃ d, cutEdgesCoincide v a mB.positions mA.positions e d :=
    ShortestCut.coincides_on_arc_component v a mB mA same.symm (cutEdgesCoincide_symm v a agree) (arcsB eB e)
  have crossing : crossingEdges (liftedGraph v a) A = crossingEdges (liftedGraph v a) B := by
    apply Subset.antisymm
    · intro p hp
      obtain ⟨q,hq⟩ := forward ⟨p,hp⟩
      have eq : p = q.val := hq.1
      rw [eq]
      exact q.property
    · intro p hp
      obtain ⟨q,hq⟩ := backward ⟨p,hp⟩
      have eq : p = q.val := hq.1
      rw [eq]
      exact q.property
  have insideB : eA.val.1 ∈ B := (congrArg Prod.fst agree.1).symm ▸ eB.property.2.1
  have equal := cut_eq_of_same_crossingEdges connected crossing (iff_of_true eA.property.2.1 insideB)
  subst B
  refine ⟨rfl,fun d => ?_⟩
  obtain ⟨e,he⟩ := forward d
  have eq : d = e := Subtype.ext he.1
  simpa only [← eq] using he.2

end
end WellNestedWordProblem.AnnulusSplitting.Tracks

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.cutFaceVariation_intersection_at_shared_edge
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.ShortestCut.same_partner_at_common_endpoint
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.ShortestCut.coincides_on_arc_component
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.ShortestCut.eq_of_common_endpoint
