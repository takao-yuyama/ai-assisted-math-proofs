import WellNestedWordProblem.AnnulusSplitting.TraceCells
import WNNormalPatternMarkedDescent

/-! Equivariant changes of sheets commute with the realization of
positioned vertices and arcs. -/

namespace WNExternal.OpenAI.Polyhedron.Voltage

open Set WellNestedWordProblem.Geometry.NormalPattern

noncomputable section

variable {V G A B : Type} [Fintype V] [DecidableEq V] [Group G]
variable [MulAction Gᵐᵒᵖ A] [MulAction Gᵐᵒᵖ B]
variable [TopologicalSpace A] [DiscreteTopology A] [TopologicalSpace B] [DiscreteTopology B]
variable {K : AbstractSimplicialComplex V} (v : Voltage K G) (φ : A → B)
variable (action : ∀ (g : G) (x : A), φ (rightAct g x) = rightAct g (φ x))

/-- Change the sheet while keeping the projected point fixed. -/
def mapTotalSheet (z : v.TotalSpace (A := A)) : v.TotalSpace (A := B) := ⟨z.1,φ z.2⟩

include action in
theorem sheetAt_mapTotalSheet (z : v.TotalSpace (A := A)) (i : V) :
    v.sheetAt (mapTotalSheet v φ z) i = φ (v.sheetAt z i) := by
  let j := (v.core (A := A)).indexAt z.1
  change rightAct (v.value j i) (φ z.2) = φ (rightAct (v.value j i) z.2)
  exact (action _ _).symm

theorem mapTotalSheet_realization {k : ℕ} (c : LiftedCell v A k) (positive : 0 < k)
    (q : simplex c.base.val) : mapTotalSheet v φ (c.realization positive q) =
      (c.mapSheet φ action).realization positive q := by
  obtain ⟨i,active⟩ := exists_positive K (c.realization positive q).1
  have member := mem_face_of_openStar active q.property
  apply v.eq_of_base_and_sheet (p := v.mapTotalSheet φ (c.realization positive q))
    (q := (c.mapSheet φ action).realization positive q) (i := i) active rfl
  rw [sheetAt_mapTotalSheet v φ action,c.sheetAt_realization positive q ⟨i,member⟩,
    (c.mapSheet φ action).sheetAt_realization positive q ⟨i,member⟩]
  rfl

end

end WNExternal.OpenAI.Polyhedron.Voltage

namespace WellNestedWordProblem.Geometry.NormalPattern.NormalType

open Set WNExternal.OpenAI.Polyhedron

noncomputable section

variable {V G A B P : Type} [Fintype V] [DecidableEq V] [Group G]
variable [MulAction Gᵐᵒᵖ A] [MulAction Gᵐᵒᵖ B]
variable [TopologicalSpace A] [DiscreteTopology A] [TopologicalSpace B] [DiscreteTopology B]
variable {K : AbstractSimplicialComplex V} {v : Voltage K G} (φ : A → B)
variable (action : ∀ (g : G) (x : A), φ (Voltage.rightAct g x) = Voltage.rightAct g (φ x))
variable (s : NormalType (LiftIncidence v A) P) (p : P → Ioo (0 : ℝ) 1)

local notation "π" => LiftedCell.sheetIncidenceCover φ action v

theorem mapTotalSheet_realizeVertex (i : P) :
    v.mapTotalSheet φ (s.realizeVertex p i) = ((π).project s).realizeVertex p i :=
  v.mapTotalSheet_realization φ action (s.edge i) (by decide) _

theorem mapTotalSheet_realizeArc (g : Germ (LiftIncidence v A) s.edge) (t : unitInterval) :
    v.mapTotalSheet φ (s.realizeArc p g t) = ((π).project s).realizeArc p ((π).germEquiv s g) t := by
  let r := (π).project s
  let h : Germ (LiftIncidence v B) r.edge := (π).germEquiv s g
  have other : (r.other h).vertex = (s.other g).vertex := by
    rw [IncidenceCover.project_other]
    rfl
  have coord : (s.realizeArc p g t).1 = (r.realizeArc p h t).1 := by
    apply Subtype.ext
    funext i
    rw [s.realizeArc_coord p g t i,r.realizeArc_coord p h t i,other]
    change (1 - (t : ℝ)) * (v.mapTotalSheet φ (s.realizeVertex p g.vertex)).1.val i +
      (t : ℝ) * (v.mapTotalSheet φ (s.realizeVertex p (s.other g).vertex)).1.val i =
        (1 - (t : ℝ)) * (r.realizeVertex p g.vertex).1.val i +
        (t : ℝ) * (r.realizeVertex p (s.other g).vertex).1.val i
    rw [mapTotalSheet_realizeVertex φ action,mapTotalSheet_realizeVertex φ action]
  obtain ⟨i,active⟩ := exists_positive K (s.realizeArc p g t).1
  obtain ⟨q,hq⟩ := s.realizeArc_mem_realization p g rfl t
  have active' : (g.face.realization (by decide) q).1 ∈ openStar K i := by rw [hq]; exact active
  have member := mem_face_of_openStar active' q.property
  apply v.eq_of_base_and_sheet (p := v.mapTotalSheet φ (s.realizeArc p g t))
    (q := r.realizeArc p h t) (i := i) active coord
  rw [v.sheetAt_mapTotalSheet φ action,s.realizeArc_sheetAt p g t ⟨i,member⟩,
    r.realizeArc_sheetAt p h t ⟨i,member⟩]
  rfl

/-- Projection of the positioned pattern realizes exactly the image
of the original trace. The sheet map need not be injective. -/
theorem mapTotalSheet_image_trace :
    v.mapTotalSheet φ '' s.trace p = ((π).project s).trace p := by
  ext z
  constructor
  · rintro ⟨_,(⟨i,rfl⟩ | ⟨g,t,inside,rfl⟩),rfl⟩
    · exact Or.inl ⟨i,(mapTotalSheet_realizeVertex φ action s p i).symm⟩
    · exact Or.inr ⟨(π).germEquiv s g,t,inside,(mapTotalSheet_realizeArc φ action s p g t).symm⟩
  · rintro (⟨i,rfl⟩ | ⟨g,t,inside,rfl⟩)
    · exact ⟨s.realizeVertex p i,Or.inl ⟨i,rfl⟩,mapTotalSheet_realizeVertex φ action s p i⟩
    · obtain ⟨h,rfl⟩ := ((π).germEquiv s).surjective g
      exact ⟨s.realizeArc p h t,Or.inr ⟨h,t,inside,rfl⟩,mapTotalSheet_realizeArc φ action s p h t⟩

end

end WellNestedWordProblem.Geometry.NormalPattern.NormalType

#print axioms WellNestedWordProblem.Geometry.NormalPattern.NormalType.mapTotalSheet_image_trace
