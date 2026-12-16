import WellNestedWordProblem.AnnulusSplitting.NormalArcCrossing

/-! The integer side sum in each lifted triangle changes by the signed
intersection count. Its changes along shared edges depend only on the
locations and signs of the pattern points on that edge. -/

namespace WellNestedWordProblem.Geometry.NormalPattern.NormalType

open Set WNExternal.OpenAI.Polyhedron
open scoped BigOperators
open WellNestedWordProblem.Geometry.LevelCrossing (side TransverseAt)

variable {V G A P : Type} [Fintype V] [DecidableEq V] [Group G] [MulAction Gᵐᵒᵖ A]
variable {K : AbstractSimplicialComplex V} {v : Voltage K G}
variable [TopologicalSpace A] [DiscreteTopology A] [Finite P]
variable {s : NormalType (LiftIncidence v A) P}

noncomputable section

variable (s) (p : P → Ioo (0 : ℝ) 1) (sign : P → V → ℤ)

/-- The sum of the weighted sides of the normal arcs. Each arc appears
twice, indexed by its two germs. -/
def faceSideSum (f : LiftedCell v A 3) (x : v.TotalSpace (A := A)) : ℤ :=
  ∑ᶠ g : s.faceGerms f, sign g.val.vertex (arcCorners g.val).corner *
    side 1 ((arcCorners g.val).arcHeight p x)

/-- Oriented sum of the pattern points on the portion of the edge from
the initial vertex to the point with the given barycentric coordinates. -/
def edgeOffset (e : LiftedCell v A 2) (i : e.base.val) (x : V → ℝ) : ℤ :=
  ∑ᶠ r : P, s.edgePointOffset p sign e i x r

variable {s sign}

omit [Finite P] in
/-- Either germ of an arc defines the same affine crossing function and
assigns it the same coefficient. -/
theorem paired_arc_crossing_data (orient : s.Coorientation sign) (g : Germ (LiftIncidence v A) s.edge) :
    (arcCorners (s.other g)).arcHeight p = (arcCorners g).arcHeight p ∧
      sign (s.other g).vertex (arcCorners (s.other g)).corner =
        sign g.vertex (arcCorners g).corner := by
  let c := arcCorners g
  have agree := (arcCorners (s.other g)).cornerData_unique c.swap
  rw [agree]
  refine ⟨ContinuousMap.ext (c.arcHeight_swap p),?_⟩
  change sign (s.other g).vertex c.corner = sign g.vertex c.corner
  exact (orient.across g (by simp [c.firstEdge]) (by simp [c.lastEdge])).symm

omit [Finite P] in
theorem faceGerm_arcHeight_eq_one_iff (f : LiftedCell v A 3) (g : s.faceGerms f)
    (q : simplex f.base.val) :
    (arcCorners g.val).arcHeight p (f.realization (by decide) q) = 1 ↔
      f.realization (by decide) q ∈ range (s.realizeArc p g.val) := by
  rcases g with ⟨⟨⟨r,face⟩,inc⟩,eq⟩
  change face = f at eq
  subst face
  let g : Germ (LiftIncidence v A) s.edge := ⟨(r,f),inc⟩
  exact (arcCorners g).arcHeight_eq_one_iff p q

omit [Finite P] in
private theorem arc_off_pattern {x : v.TotalSpace (A := A)}
    (off : x ∉ s.realizedPattern p) (g : Germ (LiftIncidence v A) s.edge) :
    x ∉ range (s.realizeArc p g) :=
  fun hit => off (Or.inr (mem_iUnion.mpr ⟨g,hit⟩))

omit [Finite P] in
private theorem exists_faceGerm_at_vertex (f : LiftedCell v A 3) (q : simplex f.base.val) (r : P)
    (same : s.realizeVertex p r = f.realization (by decide) q) :
    ∃ g : s.faceGerms f, f.realization (by decide) q ∈ range (s.realizeArc p g.val) := by
  have sub : (s.edge r).base.val ⊆ f.base.val := by
    intro j hj
    have pos := (s.realizeVertex_support p r j).mpr hj
    rw [same] at pos
    exact mem_face_of_openStar pos q.property
  have inc : (s.edge r).Incidence f := by
    refine ⟨sub,fun j => ?_⟩
    have sheet : v.sheetAt (s.realizeVertex p r) j.val = (s.edge r).sheet j :=
      (s.edge r).sheetAt_realization (by decide) _ j
    rw [same,f.sheetAt_realization (by decide) q ⟨j.val,sub j.property⟩] at sheet
    exact sheet
  let g : Germ (LiftIncidence v A) s.edge := ⟨(r,f),inc⟩
  exact ⟨⟨g,rfl⟩,0,(s.realizeArc p g).source.trans same⟩

omit [Finite P] in
/-- Every hit of the realized pattern in a triangle is a hit of one of
the arcs of that triangle, including a pattern point on a shared side. -/
theorem mem_realizedPattern_iff_faceGerm_hit (f : LiftedCell v A 3) (q : simplex f.base.val) :
    f.realization (by decide) q ∈ s.realizedPattern p ↔
      ∃ g : s.faceGerms f, f.realization (by decide) q ∈ range (s.realizeArc p g.val) := by
  constructor
  · rintro (atVertex | atArc)
    · obtain ⟨r,same⟩ := atVertex
      exact exists_faceGerm_at_vertex p f q r same
    · obtain ⟨g,u,same⟩ := mem_iUnion.mp atArc
      by_cases zero : (u : ℝ) = 0
      · have eq : u = 0 := Subtype.ext zero
        exact exists_faceGerm_at_vertex p f q g.vertex (by
          rw [eq,(s.realizeArc p g).source] at same
          exact same)
      by_cases one : (u : ℝ) = 1
      · have eq : u = 1 := Subtype.ext one
        exact exists_faceGerm_at_vertex p f q (s.other g).vertex (by
          rw [eq,(s.realizeArc p g).target] at same
          exact same)
      have inside : (u : ℝ) ∈ Ioo 0 1 := ⟨lt_of_le_of_ne u.property.1 (Ne.symm zero),
        lt_of_le_of_ne u.property.2 one⟩
      have sub : g.face.base.val ⊆ f.base.val := by
        intro j hj
        have pos := (s.realizeArc_support p g u inside j).mpr hj
        rw [same] at pos
        exact mem_face_of_openStar pos q.property
      have base : g.face.base = f.base := Subtype.ext (Finset.eq_of_subset_of_card_le sub (by
        rw [g.face.base.property.2,f.base.property.2]))
      obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0 < g.face.base.val.card by
        rw [g.face.base.property.2]; decide)
      have sheet := s.realizeArc_sheetAt p g u ⟨j,hj⟩
      rw [same,f.sheetAt_realization (by decide) q ⟨j,sub hj⟩] at sheet
      exact ⟨⟨g,LiftedCell.eq_of_base_and_sheet base hj (sub hj) sheet.symm⟩,u,same⟩
  · rintro ⟨g,hit⟩
    exact Or.inr (mem_iUnion.mpr ⟨g.val,hit⟩)

private theorem faceSideSum_sub (f : LiftedCell v A 3) (x y : v.TotalSpace (A := A)) :
    s.faceSideSum p sign f y - s.faceSideSum p sign f x =
      ∑ᶠ g : s.faceGerms f, sign g.val.vertex (arcCorners g.val).corner *
        (side 1 ((arcCorners g.val).arcHeight p y) - side 1 ((arcCorners g.val).arcHeight p x)) := by
  simp only [faceSideSum,mul_sub,finsum_sub_distrib (Set.toFinite _) (Set.toFinite _)]

/-- The doubled side sum changes between two vertices by twice the
crossing cocycle on the side joining them. -/
theorem faceSideSum_sub_at_vertices (orient : s.Coorientation sign) (f : LiftedCell v A 3)
    (i j : f.base.val) :
    s.faceSideSum p sign f (f.realization (by decide) (faceVertex (K := K) j.property)) -
      s.faceSideSum p sign f (f.realization (by decide) (faceVertex (K := K) i.property)) =
      2 * s.signedEdgeCrossing sign (i.val,f.sheet i) (j.val,f.sheet j) := by
  let point (g : s.faceGerms f) := s.pointCrossing sign g.val.vertex (i.val,f.sheet i) (j.val,f.sheet j)
  have total := s.signedEdgeCrossing_eq_faceGermSum sign
    (f := f) (x := (i.val,f.sheet i)) (y := (j.val,f.sheet j)) ⟨i.property,rfl⟩ ⟨j.property,rfl⟩
  rw [faceSideSum_sub]
  calc
    _ = ∑ᶠ g : s.faceGerms f, (point g + point (s.pairFaceGerms f g)) := by
      apply finsum_congr
      rintro ⟨⟨⟨r,face⟩,inc⟩,eq⟩
      change face = f at eq
      subst face
      let g : Germ (LiftIncidence v A) s.edge := ⟨(r,f),inc⟩
      exact ((arcCorners g).pairedPointCrossing_eq_sideDifference p orient i j).symm
    _ = _ := by
      rw [finsum_add_distrib (Set.toFinite _) (Set.toFinite _),
        finsum_comp_equiv (s.pairFaceGerms f) (f := point),← total]
      ring

/-- After subtracting the side sum at a vertex of the edge, the side sum
at any point of that edge depends only on the edge data. -/
theorem faceSideSum_sub_on_edge (orient : s.Coorientation sign) {e : LiftedCell v A 2}
    {f : LiftedCell v A 3} (inc : e.Incidence f) (i : e.base.val) (q : simplex f.base.val)
    (along : q.val ∈ simplex e.base.val) (off : f.realization (by decide) q ∉ s.realizedPattern p) :
    s.faceSideSum p sign f (f.realization (by decide) q) -
      s.faceSideSum p sign f
        (f.realization (by decide) (faceVertex (K := K) (inc.base_subset i.property))) =
      2 * s.edgeOffset p sign e i q.val := by
  classical
  let coeff := s.edgePointOffset p sign e i q.val
  let point (g : s.faceGerms f) := coeff g.val.vertex
  have total : s.edgeOffset p sign e i q.val = ∑ᶠ g : s.faceGerms f, point g := by
    apply s.finsum_eq_faceGerms
    intro r outside
    have diff : s.edge r ≠ e := fun eq => outside (eq.symm ▸ inc)
    simp [edgePointOffset,diff]
  rw [faceSideSum_sub]
  calc
    _ = ∑ᶠ g : s.faceGerms f, (point g + point (s.pairFaceGerms f g)) := by
      apply finsum_congr
      rintro ⟨⟨⟨r,face⟩,incArc⟩,eq⟩
      change face = f at eq
      subst face
      let g : Germ (LiftIncidence v A) s.edge := ⟨(r,f),incArc⟩
      apply (arcCorners g).oriented_side_on_lifted_edge p orient inc i q along
      exact fun hit => arc_off_pattern p off g (((arcCorners g).arcHeight_eq_one_iff p q).mp hit)
    _ = _ := by
      rw [finsum_add_distrib (Set.toFinite _) (Set.toFinite _),
        finsum_comp_equiv (s.pairFaceGerms f) (f := point),← total]
      ring

/-- The signed crossings along a segment in a lifted triangle, counted
with the multiplicity of the two germs, give the change in the side sum.
The endpoints may be anywhere off the pattern. -/
theorem exists_face_hits_eq_sideSum (f : LiftedCell v A 3) (γ : C(ℝ, simplex f.base.val))
    {l r : ℝ} (lr : l ≤ r) :
    let path := fun t => f.realization (by decide) (γ t)
    let level := fun (g : s.faceGerms f) t => (arcCorners g.val).arcHeight p (path t)
    path l ∉ s.realizedPattern p → path r ∉ s.realizedPattern p →
    (∀ (g : s.faceGerms f) (t : ℝ), t ∈ Ioo l r → path t ∈ range (s.realizeArc p g.val) →
      TransverseAt (level g) 1 t) →
    ∃ hits : s.faceGerms f → Finset ℝ,
      (∀ (g : s.faceGerms f) (t : ℝ), t ∈ hits g ↔ t ∈ Ioo l r ∧ path t ∈ range (s.realizeArc p g.val)) ∧
      (∑ᶠ g : s.faceGerms f, ∑ t ∈ hits g,
        sign g.val.vertex (arcCorners g.val).corner * LevelCrossing.sign (level g) 1 t) =
        s.faceSideSum p sign f (path r) - s.faceSideSum p sign f (path l) := by
  let path := fun t => f.realization (by decide) (γ t)
  let level := fun (g : s.faceGerms f) t => (arcCorners g.val).arcHeight p (path t)
  dsimp only
  intro left right transverse
  have perGerm (g : s.faceGerms f) :
      ∃ hits : Finset ℝ, (∀ t, t ∈ hits ↔ t ∈ Ioo l r ∧ path t ∈ range (s.realizeArc p g.val)) ∧
        (∑ t ∈ hits, sign g.val.vertex (arcCorners g.val).corner * LevelCrossing.sign (level g) 1 t) =
          sign g.val.vertex (arcCorners g.val).corner * (side 1 (level g r) - side 1 (level g l)) := by
    rcases g with ⟨⟨⟨q,face⟩,inc⟩,eq⟩
    change face = f at eq
    subst face
    let g : Germ (LiftIncidence v A) s.edge := ⟨(q,f),inc⟩
    exact (arcCorners g).signed_arc_count_eq_endpoint_index (sign := sign) p γ lr
      ⟨arc_off_pattern p left g,arc_off_pattern p right g⟩ (transverse ⟨g,rfl⟩)
  choose hits listed count using perGerm
  refine ⟨hits,listed,?_⟩
  rw [faceSideSum_sub]
  exact finsum_congr count

variable (s)

private def germIndex (f : LiftedCell v A 3) (g : s.faceGerms f) : ℕ :=
  let _ := Fintype.ofFinite (s.faceGerms f)
  (Fintype.equivFin (s.faceGerms f) g).val

omit [Fintype V] [TopologicalSpace A] [DiscreteTopology A] in
private theorem germIndex_injective (f : LiftedCell v A 3) : Function.Injective (s.germIndex f) := by
  let _ := Fintype.ofFinite (s.faceGerms f)
  exact Fin.val_injective.comp (Fintype.equivFin (s.faceGerms f)).injective

/-- Choose one germ from each pair. The ordering of the abstract germs
has no geometric significance. -/
def arcRepresentatives (f : LiftedCell v A 3) : Set (s.faceGerms f) :=
  {g | s.germIndex f g < s.germIndex f (s.pairFaceGerms f g)}

omit [Fintype V] [TopologicalSpace A] [DiscreteTopology A] in
/-- An assignment which agrees on the two germs of each arc sums to
twice its sum over one representative per arc. -/
theorem finsum_eq_twice_arcRepresentatives (f : LiftedCell v A 3) (weight : s.faceGerms f → ℤ)
    (invariant : ∀ g, weight (s.pairFaceGerms f g) = weight g) :
    (∑ᶠ g : s.faceGerms f, weight g) = 2 * ∑ᶠ g ∈ s.arcRepresentatives f, weight g := by
  let rep := s.arcRepresentatives f
  let part := rep.indicator weight
  have partition (g : s.faceGerms f) : weight g = part g + part (s.pairFaceGerms f g) := by
    have involution : s.pairFaceGerms f (s.pairFaceGerms f g) = g := Subtype.ext (s.other_other g.val)
    have ne : s.germIndex f g ≠ s.germIndex f (s.pairFaceGerms f g) := fun eq =>
      s.other_ne g.val (congrArg Subtype.val (s.germIndex_injective f eq).symm)
    by_cases small : g ∈ rep
    · have notOther : s.pairFaceGerms f g ∉ rep := by
        change s.germIndex f g < s.germIndex f (s.pairFaceGerms f g) at small
        change ¬ s.germIndex f (s.pairFaceGerms f g) < s.germIndex f (s.pairFaceGerms f (s.pairFaceGerms f g))
        rw [involution]
        exact small.not_gt
      simp [part,Set.indicator_of_mem small,Set.indicator_of_notMem notOther]
    · have other : s.pairFaceGerms f g ∈ rep := by
        change ¬ s.germIndex f g < s.germIndex f (s.pairFaceGerms f g) at small
        change s.germIndex f (s.pairFaceGerms f g) < s.germIndex f (s.pairFaceGerms f (s.pairFaceGerms f g))
        rw [involution]
        exact lt_of_le_of_ne (le_of_not_gt small) ne.symm
      simp [part,Set.indicator_of_notMem small,Set.indicator_of_mem other,invariant g]
  calc
    _ = ∑ᶠ g : s.faceGerms f, (part g + part (s.pairFaceGerms f g)) := finsum_congr partition
    _ = _ := by
      rw [finsum_add_distrib (Set.toFinite _) (Set.toFinite _),
        finsum_comp_equiv (s.pairFaceGerms f) (f := part),finsum_mem_def]
      change (∑ᶠ g : s.faceGerms f, part g) + (∑ᶠ g : s.faceGerms f, part g) =
        2 * ∑ᶠ g : s.faceGerms f, part g
      ring

end

end WellNestedWordProblem.Geometry.NormalPattern.NormalType
