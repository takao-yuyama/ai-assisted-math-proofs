import WellNestedWordProblem.AnnulusSplitting.PatternFaceSides

/-! Locate the trace of a normal pattern in a closed lifted simplex.
These comparisons apply also to patterns with infinitely many edges. -/

namespace WellNestedWordProblem.Geometry.NormalPattern.NormalType

open Set WNExternal.OpenAI.Polyhedron

noncomputable section

variable {V G A P : Type} [Fintype V] [DecidableEq V] [Group G] [MulAction Gᵐᵒᵖ A]
variable [TopologicalSpace A] [DiscreteTopology A]
variable {K : AbstractSimplicialComplex V} {v : Voltage K G}
variable (s : NormalType (LiftIncidence v A) P) (p : P → Ioo (0 : ℝ) 1)

theorem trace_eq_realizedPattern : s.trace p = s.realizedPattern p := by
  ext z
  constructor
  · rintro (vertex | ⟨g,t,_,eq⟩)
    · exact Or.inl vertex
    · exact Or.inr (mem_iUnion.mpr ⟨g,t,eq⟩)
  · rintro (vertex | arcs)
    · exact Or.inl vertex
    · obtain ⟨g,t,eq⟩ := mem_iUnion.mp arcs
      by_cases zero : (t : ℝ) = 0
      · have endpoint : t = 0 := Subtype.ext zero
        exact Or.inl ⟨g.vertex,(s.realizeArc p g).source.symm.trans (endpoint ▸ eq)⟩
      by_cases one : (t : ℝ) = 1
      · have endpoint : t = 1 := Subtype.ext one
        exact Or.inl ⟨(s.other g).vertex,(s.realizeArc p g).target.symm.trans (endpoint ▸ eq)⟩
      exact Or.inr ⟨g,t,⟨lt_of_le_of_ne t.property.1 (Ne.symm zero),
        lt_of_le_of_ne t.property.2 one⟩,eq⟩

/-- In a closed triangle the trace consists of the realized arcs of that
triangle, including their points on its sides. -/
theorem mem_trace_iff_faceGerm_hit (f : LiftedCell v A 3) (q : simplex f.base.val) :
    f.realization (by decide) q ∈ s.trace p ↔
      ∃ g : s.faceGerms f, f.realization (by decide) q ∈ range (s.realizeArc p g.val) := by
  rw [s.trace_eq_realizedPattern p]
  exact s.mem_realizedPattern_iff_faceGerm_hit p f q

/-- Every point of a realized arc lies in the realization of its
closed triangle. -/
theorem realizeArc_mem_realization (g : Germ (LiftIncidence v A) s.edge)
    {f : LiftedCell v A 3} (same : g.face = f) (t : unitInterval) :
    s.realizeArc p g t ∈ range (f.realization (by decide)) := by
  subst f
  let z := s.realizeArc p g t
  have support : z.1.val ∈ simplex g.face.base.val := by
    refine ⟨z.1.property.1,z.1.property.2.1,fun i absent => ?_⟩
    have vanish (r : P) (outside : i ∉ (s.edge r).base.val) : (s.realizeVertex p r).1.val i = 0 :=
      le_antisymm (le_of_not_gt fun pos => outside ((s.realizeVertex_support p r i).mp pos))
        ((s.realizeVertex p r).1.property.1 i)
    change (s.realizeArc p g t).1.val i = 0
    rw [s.realizeArc_coord p g t i,vanish g.vertex (fun h => absent (g.property.base_subset h)),
      vanish (s.other g).vertex (fun h => absent ((s.other_incidence g).base_subset h))]
    simp
  let q : simplex g.face.base.val := ⟨z.1.val,support⟩
  refine ⟨q,?_⟩
  obtain ⟨i,active⟩ := exists_positive K z.1
  have member := mem_face_of_openStar active support
  have eq : z.1 = (g.face.realization (by decide) q).1 := rfl
  symm
  apply v.eq_of_base_and_sheet active eq
  rw [show z = s.realizeArc p g t from rfl,s.realizeArc_sheetAt p g t ⟨i,member⟩,
    g.face.sheetAt_realization (by decide) q ⟨i,member⟩]

/-- A trace can meet a closed edge only at a pattern vertex on that edge. -/
theorem mem_trace_on_edge_iff (e : LiftedCell v A 2) (q : simplex e.base.val) :
    e.realization (by decide) q ∈ s.trace p ↔
      ∃ r : P, s.edge r = e ∧ s.realizeVertex p r = e.realization (by decide) q := by
  constructor
  · rintro (⟨r,hr⟩ | ⟨g,t,inside,hit⟩)
    · have incl : (s.edge r).base.val ⊆ e.base.val := by
        intro i hi
        have active := (s.realizeVertex_support p r i).mpr hi
        rw [hr] at active
        exact mem_face_of_openStar active q.property
      have base : (s.edge r).base = e.base := Subtype.ext (Finset.eq_of_subset_of_card_le incl
        (by rw [(s.edge r).base.property.2,e.base.property.2]))
      let i := edgeFirst (s.edge r).base
      let t : unitInterval := ⟨(p r).val,(p r).property.1.le,(p r).property.2.le⟩
      have sheet :
          v.sheetAt (s.realizeVertex p r) i.val = (s.edge r).sheet i :=
        (s.edge r).sheetAt_realization (by decide) (edgeParameter (s.edge r).base t) i
      rw [hr,e.sheetAt_realization (by decide) q ⟨i.val,incl i.property⟩] at sheet
      exact ⟨r,LiftedCell.eq_of_base_and_sheet base i.property (incl i.property) sheet.symm,hr⟩
    · exfalso
      have incl : g.face.base.val ⊆ e.base.val := by
        intro i hi
        have active := (s.realizeArc_support p g t inside i).mpr hi
        rw [hit] at active
        exact mem_face_of_openStar active q.property
      have cards := Finset.card_le_card incl
      rw [g.face.base.property.2,e.base.property.2] at cards
      omega
  · rintro ⟨r,_,hr⟩
    exact Or.inl ⟨r,hr⟩

/-- The trace avoids every lifted vertex. -/
theorem vertexFiber_not_mem_trace (i : V) (u : A) :
    (v.vertexFiber i u).val ∉ s.trace p := by
  have supported {j : V} (h : 0 < ((v.vertexFiber i u).val).1.val j) : j ∈ ({i} : Finset V) := by
    rw [Finset.mem_singleton]
    by_contra ne
    change 0 < (vertex K i).val j at h
    simp [vertex,ne] at h
  rintro (⟨r,eq⟩ | ⟨g,t,inside,eq⟩)
  · have incl : (s.edge r).base.val ⊆ ({i} : Finset V) := by
      intro j hj
      apply supported
      rw [← eq]
      exact (s.realizeVertex_support p r j).mpr hj
    have cards := Finset.card_le_card incl
    rw [(s.edge r).base.property.2,Finset.card_singleton] at cards
    omega
  · have incl : g.face.base.val ⊆ ({i} : Finset V) := by
      intro j hj
      apply supported
      rw [← eq]
      exact (s.realizeArc_support p g t inside j).mpr hj
    have cards := Finset.card_le_card incl
    rw [g.face.base.property.2,Finset.card_singleton] at cards
    omega

end

end WellNestedWordProblem.Geometry.NormalPattern.NormalType

#print axioms WellNestedWordProblem.Geometry.NormalPattern.NormalType.mem_trace_on_edge_iff
#print axioms WellNestedWordProblem.Geometry.NormalPattern.NormalType.mem_trace_iff_faceGerm_hit
