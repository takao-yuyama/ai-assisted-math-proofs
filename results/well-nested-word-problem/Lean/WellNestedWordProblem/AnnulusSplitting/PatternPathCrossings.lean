import WellNestedWordProblem.AnnulusSplitting.PatternFaceSides
import WellNestedWordProblem.AnnulusSplitting.PatternPotential

/-! The integer primitive of the crossing cocycle normalizes the side sums
so that they agree at junctions of a path crossing several triangles. -/

namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set WNExternal.OpenAI.Polyhedron WellNestedWordProblem.Geometry.NormalPattern
open scoped BigOperators
open WellNestedWordProblem.Geometry.LevelCrossing (TransverseAt)

variable {V G P : Type} [Fintype V] [DecidableEq V] [Group G] [Finite P]
variable {K : AbstractSimplicialComplex V} {v : Voltage K G} {a : G}

attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusPatternPathCrossings : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {s : NormalType (LiftIncidence v (Geometry.Schreier.Vertex a)) P} {sign : P → V → ℤ}

namespace PatternPotential

noncomputable section

variable (H : PatternPotential s sign) (p : P → Ioo (0 : ℝ) 1)

private def firstCorner (f : CoverCell v a 3) : f.base.val :=
  ⟨(Finset.card_pos.mp (show 0 < f.base.val.card by rw [f.base.property.2]; decide)).choose,
    (Finset.card_pos.mp (show 0 < f.base.val.card by rw [f.base.property.2]; decide)).choose_spec⟩

/-- The doubled integer height on a triangle, normalized at one of its vertices. -/
def faceHeight (f : CoverCell v a 3) (q : simplex f.base.val) : ℤ :=
  let i := firstCorner f
  2 * H.vertexValue (i.val,f.sheet i) +
    (s.faceSideSum p sign f (f.realization (by decide) q) -
      s.faceSideSum p sign f (f.realization (by decide) (faceVertex (K := K) i.property)))

omit [Fintype V] [Finite P] in
private theorem vertexValue_sub {k : ℕ} (f : CoverCell v a k) (i j : f.base.val) :
    s.signedEdgeCrossing sign (i.val,f.sheet i) (j.val,f.sheet j) =
      H.vertexValue (j.val,f.sheet j) - H.vertexValue (i.val,f.sheet i) := by
  classical
  by_cases eq : i = j
  · subst j
    simp
  have ne : i.val ≠ j.val := fun h => eq (Subtype.ext h)
  have edge : {i.val,j.val} ∈ K.faces := by
    apply (K.isRelLowerSet_faces f.base.property.1).2 _ (by simp)
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact i.property
    · obtain rfl := Finset.mem_singleton.mp hx
      exact j.property
  exact H.alongEdge ⟨⟨ne,edge⟩,(f.coherent i j).symm⟩

/-- The same height can be computed from any vertex of the triangle. -/
theorem faceHeight_from_vertex (orient : s.Coorientation sign) (f : CoverCell v a 3)
    (i : f.base.val) (q : simplex f.base.val) :
    H.faceHeight p f q = 2 * H.vertexValue (i.val,f.sheet i) +
      (s.faceSideSum p sign f (f.realization (by decide) q) -
        s.faceSideSum p sign f (f.realization (by decide) (faceVertex (K := K) i.property))) := by
  have side := s.faceSideSum_sub_at_vertices p orient f (firstCorner f) i
  rw [H.vertexValue_sub f (firstCorner f) i] at side
  unfold faceHeight
  dsimp only
  omega

theorem faceHeight_at_vertex (orient : s.Coorientation sign) (f : CoverCell v a 3) (i : f.base.val) :
    H.faceHeight p f (faceVertex (K := K) i.property) = 2 * H.vertexValue (i.val,f.sheet i) := by
  rw [H.faceHeight_from_vertex p orient f i]
  simp

/-- On an edge the normalized height uses just the common edge and its pattern points. -/
theorem faceHeight_on_edge (orient : s.Coorientation sign) {e : CoverCell v a 2}
    {f : CoverCell v a 3} (inc : e.Incidence f) (i : e.base.val) (q : simplex f.base.val)
    (along : q.val ∈ simplex e.base.val) (off : f.realization (by decide) q ∉ s.realizedPattern p) :
    H.faceHeight p f q = 2 * (H.vertexValue (i.val,e.sheet i) + s.edgeOffset p sign e i q.val) := by
  rw [H.faceHeight_from_vertex p orient f ⟨i.val,inc.base_subset i.property⟩,
    s.faceSideSum_sub_on_edge p orient inc i q along off,inc.sheet_eq i]
  ring

private def carrierCell (z : CosetCover v a) {k : ℕ} (size : (positiveSupport v a z).card = k) :
    CoverCell v a k where
  base := ⟨positiveSupport v a z, positiveSupport_face v a z,size⟩
  sheet i := v.sheetAt z i.val
  coherent i j := v.sheetAt_chart ((mem_positiveSupport v a).mp i.property)
    ((mem_positiveSupport v a).mp j.property)

private theorem carrier_incident {k : ℕ} {z : CosetCover v a}
    (size : (positiveSupport v a z).card = k) (f : CoverCell v a 3) (q : simplex f.base.val)
    (atPoint : f.realization (by decide) q = z) :
    (carrierCell z size).Incidence f := by
  subst z
  have sub : (carrierCell _ size).base.val ⊆ f.base.val :=
    fun _ hi => mem_face_of_openStar ((mem_positiveSupport v a).mp hi) q.property
  exact ⟨sub,fun i => (f.sheetAt_realization (by decide) q ⟨i.val,sub i.property⟩).symm⟩

private theorem val_eq_vertex_of_support_singleton {z : CosetCover v a} {i : V}
    (one : positiveSupport v a z = {i}) : z.1.val = (vertex K i).val := by
  have support := point_mem_supportSimplex v a z
  rw [one] at support
  have atI : z.1.val i = 1 := by
    have total := support.2.1
    rwa [← Finset.sum_subset (Finset.subset_univ ({i} : Finset V)) (fun j _ hj => support.2.2 j hj),
      Finset.sum_singleton] at total
  funext j
  by_cases eq : j = i
  · subst j
    rw [vertex_coordinate_self,atI]
  · rw [support.2.2 j (by simpa only [Finset.mem_singleton] using eq)]
    simp [vertex,eq]

/-- Two lifted triangles give the same normalized height at a common
point off the pattern. The support of the point determines whether the
junction occurs at a vertex, on a shared side, or inside the same face. -/
theorem faceHeight_eq_of_realization_eq (orient : s.Coorientation sign)
    {f g : CoverCell v a 3} {x : simplex f.base.val} {y : simplex g.base.val}
    (same : f.realization (by decide) x = g.realization (by decide) y)
    (off : f.realization (by decide) x ∉ s.realizedPattern p) :
    H.faceHeight p f x = H.faceHeight p g y := by
  let z := f.realization (by decide) x
  have sub : positiveSupport v a z ⊆ f.base.val :=
    fun _ hi => mem_face_of_openStar ((mem_positiveSupport v a).mp hi) x.property
  have bound := Finset.card_le_card sub
  rw [f.base.property.2] at bound
  have pos : 0 < (positiveSupport v a z).card := by
    obtain ⟨i,hi⟩ := exists_positive K z.1
    exact Finset.card_pos.mpr ⟨i,(mem_positiveSupport v a).mpr hi⟩
  have sizes : (positiveSupport v a z).card = 1 ∨ (positiveSupport v a z).card = 2 ∨
      (positiveSupport v a z).card = 3 := by omega
  have coords : x.val = y.val := congrArg (fun w : CosetCover v a => w.1.val) same
  rcases sizes with one | two | three
  · let c := carrierCell z one
    have cf := carrier_incident one f x rfl
    have cg := carrier_incident one g y same.symm
    obtain ⟨i,hi⟩ := Finset.card_eq_one.mp one
    let i₀ : c.base.val := ⟨i,by change i ∈ positiveSupport v a z; simp [hi]⟩
    let i₁ : f.base.val := ⟨i,cf.base_subset i₀.property⟩
    let i₂ : g.base.val := ⟨i,cg.base_subset i₀.property⟩
    have value := val_eq_vertex_of_support_singleton hi
    have hx : x = faceVertex (K := K) i₁.property := Subtype.ext value
    have hy : y = faceVertex (K := K) i₂.property := Subtype.ext (coords.symm.trans value)
    rw [hx,hy,H.faceHeight_at_vertex p orient f i₁,H.faceHeight_at_vertex p orient g i₂]
    exact congrArg (fun t => 2 * H.vertexValue (i,t)) ((cf.sheet_eq i₀).trans (cg.sheet_eq i₀).symm)
  · let e := carrierCell z two
    have ef := carrier_incident two f x rfl
    have eg := carrier_incident two g y same.symm
    obtain ⟨i,hi⟩ := exists_positive K z.1
    let j : e.base.val := ⟨i,(mem_positiveSupport v a).mpr hi⟩
    have onEdge : x.val ∈ simplex e.base.val := point_mem_supportSimplex v a z
    rw [H.faceHeight_on_edge p orient ef j x onEdge off,
      H.faceHeight_on_edge p orient eg j y (coords ▸ onEdge) (same ▸ off),coords]
  · let c := carrierCell z three
    have cf := carrier_incident three f x rfl
    have cg := carrier_incident three g y same.symm
    have baseF : c.base = f.base := Subtype.ext (Finset.eq_of_subset_of_card_le cf.base_subset
      (by rw [c.base.property.2,f.base.property.2]))
    have baseG : c.base = g.base := Subtype.ext (Finset.eq_of_subset_of_card_le cg.base_subset
      (by rw [c.base.property.2,g.base.property.2]))
    have eq : f = g := LiftedCell.eq_of_incident_same_base (by decide) cf cg (baseF.symm.trans baseG)
    subst g
    exact congrArg (H.faceHeight p f) (Subtype.ext coords)

/-- In a triangle that contains no arcs, the doubled integer height
agrees with twice the affine extension. -/
theorem faceHeight_cast_of_isEmpty (orient : s.Coorientation sign) (f : CoverCell v a 3)
    (q : simplex f.base.val) [IsEmpty (s.faceGerms f)] :
    (H.faceHeight p f q : ℝ) = 2 * H.affineHeight (f.realization (by decide) q) := by
  let i := firstCorner f
  have potential (j : f.base.val) : H.vertexValue (j.val,f.sheet j) = H.vertexValue (i.val,f.sheet i) := by
    have diff := H.vertexValue_sub f i j
    rw [s.signedEdgeCrossing_eq_faceGermSum sign (f := f)
      (x := (i.val,f.sheet i)) (y := (j.val,f.sheet j)) ⟨i.property,rfl⟩ ⟨j.property,rfl⟩,
      finsum_of_isEmpty] at diff
    omega
  have affine : H.affineHeight (f.realization (by decide) q) = (H.vertexValue (i.val,f.sheet i) : ℝ) := by
    change (∑ j : V, q.val j * (H.vertexValue
      (j,v.sheetAt (f.realization (by decide) q) j) : ℝ)) = _
    calc
      _ = ∑ j : V, q.val j * (H.vertexValue (i.val,f.sheet i) : ℝ) := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases mem : j ∈ f.base.val
        · rw [f.sheetAt_realization (by decide) q ⟨j,mem⟩,potential ⟨j,mem⟩]
        · rw [q.property.2.2 j mem,zero_mul,zero_mul]
      _ = _ := by rw [← Finset.sum_mul,q.property.2.1,one_mul]
  rw [affine,H.faceHeight_from_vertex p orient f i]
  simp [NormalType.faceSideSum,finsum_of_isEmpty]

end

end PatternPotential

open scoped Topology

/-- A subdivision of a continuous test path into consecutive pieces in
lifted triangles. Its breakpoints avoid the pattern, and the pieces
are transverse to every arc that they meet. -/
structure TransverseSubdivision (s : NormalType (LiftIncidence v (Geometry.Schreier.Vertex a)) P)
    (p : P → Ioo (0 : ℝ) 1) (γ : C(ℝ, CosetCover v a)) {n : ℕ} (t : Fin (n + 2) → ℝ) where
  ordered : Monotone t
  face : Fin (n + 1) → CoverCell v a 3
  chart (j : Fin (n + 1)) : C(ℝ, simplex (face j).base.val)
  realizes (j : Fin (n + 1)) (u : ℝ) (hu : u ∈ Icc (t j.castSucc) (t j.succ)) :
    (face j).realization (by decide) (chart j u) = γ u
  avoids (j : Fin (n + 2)) : γ (t j) ∉ s.realizedPattern p
  transverse (j : Fin (n + 1)) (g : s.faceGerms (face j)) (u : ℝ)
      (hu : u ∈ Ioo (t j.castSucc) (t j.succ)) (hit : γ u ∈ range (s.realizeArc p g.val)) :
    TransverseAt (fun r => (NormalType.arcCorners g.val).arcHeight p
      ((face j).realization (by decide) (chart j r))) 1 u

namespace TransverseSubdivision

noncomputable section

variable {p : P → Ioo (0 : ℝ) 1} {γ : C(ℝ, CosetCover v a)} {n : ℕ} {t : Fin (n + 2) → ℝ}
variable (D : TransverseSubdivision s p γ t)

include D in
omit [Finite P] in
private theorem left_le_right (j : Fin (n + 1)) : t j.castSucc ≤ t j.succ := by
  exact D.ordered (Nat.le_succ _)

omit [Finite P] in
private theorem realizes_left (j : Fin (n + 1)) :
    (D.face j).realization (by decide) (D.chart j (t j.castSucc)) = γ (t j.castSucc) :=
  D.realizes j _ ⟨le_rfl,D.left_le_right j⟩

omit [Finite P] in
private theorem realizes_right (j : Fin (n + 1)) :
    (D.face j).realization (by decide) (D.chart j (t j.succ)) = γ (t j.succ) :=
  D.realizes j _ ⟨D.left_le_right j,le_rfl⟩

/-- View each breakpoint in its outgoing triangle, and the last one in
its incoming triangle. -/
def junction (j : Fin (n + 2)) : Σ f : CoverCell v a 3, simplex f.base.val :=
  Fin.lastCases ⟨D.face (Fin.last n),D.chart (Fin.last n) (t (Fin.last (n + 1)))⟩
    (fun i => ⟨D.face i,D.chart i (t i.castSucc)⟩) j

omit [Finite P] in
theorem junction_realizes (j : Fin (n + 2)) :
    (D.junction j).1.realization (by decide) (D.junction j).2 = γ (t j) := by
  let realize (z : Σ f : CoverCell v a 3, simplex f.base.val) := z.1.realization (by decide) z.2
  refine Fin.lastCases ?_ (fun i => ?_) j
  · change realize (D.junction (Fin.last (n + 1))) = _
    have eq : D.junction (Fin.last (n + 1)) =
        ⟨D.face (Fin.last n),D.chart (Fin.last n) (t (Fin.last (n + 1)))⟩ := Fin.lastCases_last
    exact (congrArg realize eq).trans (D.realizes_right (Fin.last n))
  · change realize (D.junction i.castSucc) = _
    have eq : D.junction i.castSucc = ⟨D.face i,D.chart i (t i.castSucc)⟩ := Fin.lastCases_castSucc i
    exact (congrArg realize eq).trans (D.realizes_left i)

omit [Finite P] in
/-- A hit between the outer endpoints is in the open interval of some
piece, and is a hit of an arc in that piece's triangle. -/
theorem exists_faceGerm_at_hit {u : ℝ} (within : u ∈ Ioo (t 0) (t (Fin.last (n + 1))))
    (hit : γ u ∈ s.realizedPattern p) :
    ∃ i : Fin (n + 1), ∃ g : s.faceGerms (D.face i),
      u ∈ Ioo (t i.castSucc) (t i.succ) ∧ γ u ∈ range (s.realizeArc p g.val) := by
  classical
  let passed (k : ℕ) := ∃ hk : k < n + 2, u < t ⟨k,hk⟩
  have existsPassed : ∃ k : ℕ, passed k := ⟨n + 1,Nat.lt_succ_self _,within.2⟩
  let k := Nat.find existsPassed
  obtain ⟨hk,after⟩ := Nat.find_spec existsPassed
  have positive : 0 < k := by
    by_contra! zero
    have eq : k = 0 := by omega
    have : u < t 0 := by simpa [k,eq] using after
    exact within.1.not_gt this
  let i : Fin (n + 1) := ⟨k - 1,by omega⟩
  have next : i.succ = (⟨k,hk⟩ : Fin (n + 2)) := Fin.ext (by dsimp [i]; omega)
  have before : t i.castSucc ≤ u := by
    apply le_of_not_gt
    intro le
    have minimal := Nat.find_min' existsPassed (show passed (k - 1) from ⟨i.castSucc.isLt,le⟩)
    change k ≤ k - 1 at minimal
    omega
  have ne : t i.castSucc ≠ u := fun eq => D.avoids i.castSucc (eq ▸ hit)
  have here : u ∈ Ioo (t i.castSucc) (t i.succ) := ⟨lt_of_le_of_ne before ne,next.symm ▸ after⟩
  have realization := D.realizes i u ⟨here.1.le,here.2.le⟩
  obtain ⟨g,atArc⟩ := (NormalType.mem_realizedPattern_iff_faceGerm_hit p (D.face i) (D.chart i u)).mp
    (realization ▸ hit)
  exact ⟨i,g,here,realization ▸ atArc⟩

/-- The linear height used to orient crossings of a germ on one piece of
the path. -/
def arcHeightAlong (i : Fin (n + 1)) (g : s.faceGerms (D.face i)) (u : ℝ) : ℝ :=
  (NormalType.arcCorners g.val).arcHeight p ((D.face i).realization (by decide) (D.chart i u))

private theorem sum_sub_adjacent (h : Fin (n + 2) → ℤ) :
    (∑ i : Fin (n + 1), (h i.succ - h i.castSucc)) = h (Fin.last (n + 1)) - h 0 := by
  have eq := (Fin.sum_univ_succ h).symm.trans (Fin.sum_univ_castSucc h)
  rw [Finset.sum_sub_distrib]
  omega

/-- Local signed intersection counts telescope across all the
breakpoints. Both germs of each arc are used, so the height difference
on the right is the doubled height difference. -/
theorem exists_hits_eq_faceHeight_difference (H : PatternPotential s sign)
    (orient : s.Coorientation sign) :
    ∃ hits : (i : Fin (n + 1)) → s.faceGerms (D.face i) → Finset ℝ,
      (∀ i g u, u ∈ hits i g ↔
        u ∈ Ioo (t i.castSucc) (t i.succ) ∧ γ u ∈ range (s.realizeArc p g.val)) ∧
      (∑ i : Fin (n + 1), ∑ᶠ g : s.faceGerms (D.face i), ∑ u ∈ hits i g,
        sign g.val.vertex (NormalType.arcCorners g.val).corner *
          Geometry.LevelCrossing.sign (D.arcHeightAlong i g) 1 u) =
        H.faceHeight p (D.junction (Fin.last (n + 1))).1 (D.junction (Fin.last (n + 1))).2 -
          H.faceHeight p (D.junction 0).1 (D.junction 0).2 := by
  let value (j : Fin (n + 2)) := H.faceHeight p (D.junction j).1 (D.junction j).2
  have perPiece (i : Fin (n + 1)) :
      ∃ hits : s.faceGerms (D.face i) → Finset ℝ,
        (∀ g u, u ∈ hits g ↔ u ∈ Ioo (t i.castSucc) (t i.succ) ∧
          γ u ∈ range (s.realizeArc p g.val)) ∧
        (∑ᶠ g : s.faceGerms (D.face i), ∑ u ∈ hits g,
          sign g.val.vertex (NormalType.arcCorners g.val).corner *
            Geometry.LevelCrossing.sign (D.arcHeightAlong i g) 1 u) = value i.succ - value i.castSucc := by
    have leftOff : (D.face i).realization (by decide) (D.chart i (t i.castSucc)) ∉
        s.realizedPattern p := D.realizes_left i ▸ D.avoids i.castSucc
    have rightOff : (D.face i).realization (by decide) (D.chart i (t i.succ)) ∉
        s.realizedPattern p := D.realizes_right i ▸ D.avoids i.succ
    obtain ⟨hits,listed,count⟩ := NormalType.exists_face_hits_eq_sideSum (s := s) p (sign := sign)
      (D.face i) (D.chart i) (D.left_le_right i) leftOff rightOff (fun g u hu hit =>
        D.transverse i g u hu (D.realizes i u ⟨hu.1.le,hu.2.le⟩ ▸ hit))
    refine ⟨hits,fun g u => (listed g u).trans (and_congr_right (fun hu => by
      change (D.face i).realization (by decide) (D.chart i u) ∈ range (s.realizeArc p g.val) ↔ _
      rw [D.realizes i u ⟨hu.1.le,hu.2.le⟩])),?_⟩
    have left := H.faceHeight_eq_of_realization_eq p orient
      ((D.realizes_left i).trans (D.junction_realizes i.castSucc).symm) leftOff
    have right := H.faceHeight_eq_of_realization_eq p orient
      ((D.realizes_right i).trans (D.junction_realizes i.succ).symm) rightOff
    rw [← show H.faceHeight p (D.face i) (D.chart i (t i.succ)) = value i.succ from right,
      ← show H.faceHeight p (D.face i) (D.chart i (t i.castSucc)) = value i.castSucc from left]
    change (∑ᶠ g : s.faceGerms (D.face i), ∑ u ∈ hits g,
      sign g.val.vertex (NormalType.arcCorners g.val).corner *
        Geometry.LevelCrossing.sign (D.arcHeightAlong i g) 1 u) = _ at count
    rw [count]
    unfold PatternPotential.faceHeight
    dsimp only
    omega
  choose hits listed count using perPiece
  refine ⟨hits,listed,?_⟩
  simp_rw [count]
  exact sum_sub_adjacent value

private def arcNeighborhood (s : NormalType (LiftIncidence v (Geometry.Schreier.Vertex a)) P) :
    Set (CosetCover v a) :=
  ⋃ g : Germ (LiftIncidence v (Geometry.Schreier.Vertex a)) s.edge, range (g.face.realization (by decide))

private theorem isCompact_arcNeighborhood : IsCompact (arcNeighborhood s) := by
  let _ : Finite (Germ (LiftIncidence v (Geometry.Schreier.Vertex a)) s.edge) :=
    (LiftedCell.incidenceCover v (Geometry.Schreier.Vertex a)).finite_germs s
  refine isCompact_iUnion fun g => ?_
  let _ : CompactSpace (simplex g.face.base.val) := isCompact_iff_compactSpace.mp (simplex_compact _)
  exact isCompact_range (g.face.realization (by decide)).continuous

omit [Finite P] in
private theorem isEmpty_faceGerms_of_outside {f : CoverCell v a 3} (q : simplex f.base.val)
    (outside : f.realization (by decide) q ∉ arcNeighborhood s) : IsEmpty (s.faceGerms f) := by
  refine ⟨fun g => outside (mem_iUnion.mpr ⟨g.val,?_⟩)⟩
  rcases g with ⟨⟨⟨r,face⟩,inc⟩,eq⟩
  change face = f at eq
  subst face
  exact mem_range_self q

/-- Far enough along a proper curve, all intersections lie inside the
subdivision window and all endpoint charts have the affine height.
The sum over the two germs of each transverse arc is twice the stable index. -/
theorem exists_tail_window_for_arc_counts (H : PatternPotential s sign)
    (orient : s.Coorientation sign) (proper : IsProperMap γ) {index : ℤ}
    (stable : StableAffineIndex (fun u => H.affineHeight (γ u)) index) :
    ∃ L R : ℝ, L < R ∧ (∀ u, γ u ∈ s.realizedPattern p → u ∈ Ioo L R) ∧
      ∀ {n : ℕ} {t : Fin (n + 2) → ℝ} (D : TransverseSubdivision s p γ t),
        t 0 ≤ L → R ≤ t (Fin.last (n + 1)) →
        ∃ hits : (i : Fin (n + 1)) → s.faceGerms (D.face i) → Finset ℝ,
          (∀ i g u, u ∈ hits i g ↔
            u ∈ Ioo (t i.castSucc) (t i.succ) ∧ γ u ∈ range (s.realizeArc p g.val)) ∧
          (∑ i : Fin (n + 1), ∑ᶠ g : s.faceGerms (D.face i), ∑ u ∈ hits i g,
            sign g.val.vertex (NormalType.arcCorners g.val).corner *
              Geometry.LevelCrossing.sign (D.arcHeightAlong i g) 1 u) = 2 * index := by
  obtain ⟨l,r,lr,low,high,left,right,sub⟩ := stable
  have compact : IsCompact (γ ⁻¹' (arcNeighborhood s ∪ s.realizedPattern p)) :=
    proper.isCompact_preimage (isCompact_arcNeighborhood.union (NormalType.isCompact_realizedPattern p))
  obtain ⟨l₀,lower⟩ := compact.bddBelow
  obtain ⟨r₀,upper⟩ := compact.bddAbove
  let L := min l l₀ - 1
  let R := max r r₀ + 1
  have Lsmall : L < l := by dsimp [L]; linarith [min_le_left l l₀]
  have Rlarge : r < R := by dsimp [R]; linarith [le_max_left r r₀]
  have within (u : ℝ) (near : γ u ∈ arcNeighborhood s ∪ s.realizedPattern p) : u ∈ Ioo L R := by
    have low := lower near
    have high := upper near
    dsimp [L,R]
    exact ⟨by linarith [min_le_right l l₀],by linarith [le_max_right r r₀]⟩
  refine ⟨L,R,(Lsmall.trans_le lr).trans Rlarge,fun u hu => within u (Or.inr hu),?_⟩
  intro m τ pieces atLeft atRight
  have tailValue (j : Fin (m + 2)) (outside : γ (τ j) ∉ arcNeighborhood s) :
      (H.faceHeight p (pieces.junction j).1 (pieces.junction j).2 : ℝ) =
        2 * H.affineHeight (γ (τ j)) := by
    let _ := isEmpty_faceGerms_of_outside (pieces.junction j).2
      (show (pieces.junction j).1.realization (by decide) (pieces.junction j).2 ∉ arcNeighborhood s by
        rwa [pieces.junction_realizes j])
    rw [H.faceHeight_cast_of_isEmpty p orient,pieces.junction_realizes j]
  have lowHeight := tailValue 0 (fun hit => (within _ (Or.inl hit)).1.not_ge atLeft)
  have highHeight := tailValue (Fin.last (m + 1)) (fun hit => (within _ (Or.inl hit)).2.not_ge atRight)
  dsimp only at left right
  rw [left _ (atLeft.trans Lsmall.le)] at lowHeight
  rw [right _ (Rlarge.le.trans atRight)] at highHeight
  obtain ⟨hits,listed,count⟩ := pieces.exists_hits_eq_faceHeight_difference H orient
  refine ⟨hits,listed,count.trans ?_⟩
  have lo : H.faceHeight p (pieces.junction 0).1 (pieces.junction 0).2 = 2 * low := by
    exact_mod_cast lowHeight
  have hi : H.faceHeight p (pieces.junction (Fin.last (m + 1))).1
      (pieces.junction (Fin.last (m + 1))).2 = 2 * high := by
    exact_mod_cast highHeight
  omega

/-- Signed intersection number for a subdivision, counting each arc
of the pattern once, with multiplicity for distinct arcs. -/
def intersectionCount (sign : P → V → ℤ)
    (hits : (i : Fin (n + 1)) → s.faceGerms (D.face i) → Finset ℝ) : ℤ :=
  ∑ i : Fin (n + 1), ∑ᶠ g ∈ s.arcRepresentatives (D.face i), ∑ u ∈ hits i g,
    sign g.val.vertex (NormalType.arcCorners g.val).corner *
      Geometry.LevelCrossing.sign (D.arcHeightAlong i g) 1 u

private theorem germ_count_eq_twice_intersectionCount (orient : s.Coorientation sign)
    (hits : (i : Fin (n + 1)) → s.faceGerms (D.face i) → Finset ℝ)
    (listed : ∀ i g u, u ∈ hits i g ↔
      u ∈ Ioo (t i.castSucc) (t i.succ) ∧ γ u ∈ range (s.realizeArc p g.val)) :
    (∑ i : Fin (n + 1), ∑ᶠ g : s.faceGerms (D.face i), ∑ u ∈ hits i g,
      sign g.val.vertex (NormalType.arcCorners g.val).corner *
        Geometry.LevelCrossing.sign (D.arcHeightAlong i g) 1 u) = 2 * D.intersectionCount sign hits := by
  classical
  let weight (i : Fin (n + 1)) (g : s.faceGerms (D.face i)) := ∑ u ∈ hits i g,
    sign g.val.vertex (NormalType.arcCorners g.val).corner *
      Geometry.LevelCrossing.sign (D.arcHeightAlong i g) 1 u
  change (∑ i, ∑ᶠ g, weight i g) = 2 * ∑ i, ∑ᶠ g ∈ s.arcRepresentatives (D.face i), weight i g
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply s.finsum_eq_twice_arcRepresentatives
  intro g
  let g' := s.pairFaceGerms (D.face i) g
  obtain ⟨sameHeight,sameSign⟩ := NormalType.paired_arc_crossing_data p orient g.val
  have levelEq : D.arcHeightAlong i g' = D.arcHeightAlong i g :=
    funext fun u => DFunLike.congr_fun sameHeight ((D.face i).realization (by decide) (D.chart i u))
  have sameHits : hits i g' = hits i g := by
    ext u
    rw [listed,listed]
    apply and_congr_right
    intro hu
    rw [← D.realizes i u ⟨hu.1.le,hu.2.le⟩,
      ← NormalType.faceGerm_arcHeight_eq_one_iff p (D.face i) g' (D.chart i u),
      ← NormalType.faceGerm_arcHeight_eq_one_iff p (D.face i) g (D.chart i u)]
    exact Iff.of_eq (congrArg (fun f : ℝ → ℝ => f u = 1) levelEq)
  change weight i g' = weight i g
  change sign g'.val.vertex (NormalType.arcCorners g'.val).corner = _ at sameSign
  simp only [weight,sameHits,sameSign,levelEq]

/-- A signed count on every transverse subdivision of a sufficiently
large interval. All hits are within that interval. -/
def StableIntersectionCount (s : NormalType (LiftIncidence v (Geometry.Schreier.Vertex a)) P)
    (p : P → Ioo (0 : ℝ) 1) (sign : P → V → ℤ) (γ : C(ℝ, CosetCover v a)) (index : ℤ) : Prop :=
    ∃ L R : ℝ, L < R ∧ (∀ u, γ u ∈ s.realizedPattern p → u ∈ Ioo L R) ∧
      ∀ {n : ℕ} {t : Fin (n + 2) → ℝ} (D : TransverseSubdivision s p γ t),
        t 0 ≤ L → R ≤ t (Fin.last (n + 1)) →
        ∃ hits : (i : Fin (n + 1)) → s.faceGerms (D.face i) → Finset ℝ,
          (∀ i g u, u ∈ hits i g ↔
            u ∈ Ioo (t i.castSucc) (t i.succ) ∧ γ u ∈ range (s.realizeArc p g.val)) ∧
          (∀ u, γ u ∈ s.realizedPattern p → ∃ i g, u ∈ hits i g) ∧
          D.intersectionCount sign hits = index

/-- Every transverse subdivision of a sufficiently large interval on a
proper curve computes its stable affine index by signed geometric intersections. -/
theorem exists_tail_window_for_intersection_count (H : PatternPotential s sign)
    (orient : s.Coorientation sign) (proper : IsProperMap γ) {index : ℤ}
    (stable : StableAffineIndex (fun u => H.affineHeight (γ u)) index) :
    StableIntersectionCount s p sign γ index := by
  obtain ⟨L,R,ordered,within,counts⟩ := exists_tail_window_for_arc_counts H orient proper stable
  refine ⟨L,R,ordered,within,?_⟩
  intro m τ D starts finishes
  obtain ⟨hits,listed,count⟩ := counts D starts finishes
  have geometric := D.germ_count_eq_twice_intersectionCount orient hits listed
  rw [count] at geometric
  refine ⟨hits,listed,?_,by omega⟩
  intro u hit
  have ht := within u hit
  obtain ⟨i,g,locate,atArc⟩ := D.exists_faceGerm_at_hit
    ⟨starts.trans_lt ht.1,ht.2.trans_le finishes⟩ hit
  exact ⟨i,g,(listed i g u).mpr ⟨locate,atArc⟩⟩

end

end TransverseSubdivision

end WellNestedWordProblem.AnnulusSplitting.Tracks
