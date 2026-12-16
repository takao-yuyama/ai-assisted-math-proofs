import WellNestedWordProblem.AnnulusSplitting.NormalArcCrossing

/-! The regions between two realized normal arcs in one triangle are
intersections of affine half-planes, so straight paths stay in a region. -/

namespace WellNestedWordProblem.Geometry.NormalPattern.NormalType

open Set WNExternal.OpenAI.Polyhedron

noncomputable section

variable {V G A P Q : Type} [Fintype V] [DecidableEq V] [Group G] [MulAction Gᵐᵒᵖ A]
variable [TopologicalSpace A] [DiscreteTopology A]
variable {K : AbstractSimplicialComplex V} {v : Voltage K G}
variable {s : NormalType (LiftIncidence v A) P} {s' : NormalType (LiftIncidence v A) Q}
variable {g : Germ (LiftIncidence v A) s.edge} {h : Germ (LiftIncidence v A) s'.edge}

namespace ArcCorners

variable (c : ArcCorners g) (p : P → Ioo (0 : ℝ) 1)

/-- The open half of the arc's line chosen by its common corner or by
the other two corners. -/
def onSide (towardCorner : Bool) (z : v.TotalSpace (A := A)) : Prop :=
  if towardCorner then c.arcHeight p z < 1 else 1 < c.arcHeight p z

theorem onSide_not_mem_arc {towardCorner : Bool} {z : v.TotalSpace (A := A)}
    (side : c.onSide p towardCorner z) : z ∉ range (s.realizeArc p g) := by
  rintro ⟨t,rfl⟩
  cases towardCorner <;> simp [onSide,c.arcHeight_realizeArc] at side

/-- The arc's height interpolates linearly along a straight path in the
lifted triangle. -/
theorem arcHeight_simplexPath {f : LiftedCell v A 3} (same : g.face = f)
    (x y : simplex f.base.val) (t : unitInterval) :
    c.arcHeight p (f.realization (by decide) (simplexPath x y t)) =
      (1 - (t : ℝ)) * c.arcHeight p (f.realization (by decide) x) +
        (t : ℝ) * c.arcHeight p (f.realization (by decide) y) := by
  subst f
  have coordinate (z : simplex g.face.base.val) (i : V) :
      (g.face.realization (by decide) z).1.val i = z.val i := rfl
  simp only [arcHeight,ContinuousMap.coe_mk,coordinate,
    simplexPath_val,AffineMap.lineMap_apply_module,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem onSide_simplexPath {f : LiftedCell v A 3} (same : g.face = f)
    (towardCorner : Bool) {x y : simplex f.base.val}
    (left : c.onSide p towardCorner (f.realization (by decide) x))
    (right : c.onSide p towardCorner (f.realization (by decide) y)) (t : unitInterval) :
    c.onSide p towardCorner (f.realization (by decide) (simplexPath x y t)) := by
  have positive : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.property.2
  have total : 1 - (t : ℝ) + t = 1 := sub_add_cancel _ _
  cases towardCorner
  · simp only [onSide,Bool.false_eq_true,ite_false] at left right ⊢
    rw [c.arcHeight_simplexPath p same]
    exact convex_Ioi (1 : ℝ) left right positive t.property.1 total
  · simp only [onSide,ite_true] at left right ⊢
    rw [c.arcHeight_simplexPath p same]
    exact convex_Iio (1 : ℝ) left right positive t.property.1 total

/-- Two points in the same open halves of two arcs in a lifted triangle
can be joined within those halves, along the straight path in the face. -/
theorem joinedIn_two_sides (d : ArcCorners h) (q : Q → Ioo (0 : ℝ) 1) (same : h.face = g.face)
    (firstSide secondSide : Bool) {x y : simplex g.face.base.val}
    (leftA : c.onSide p firstSide (g.face.realization (by decide) x))
    (rightA : c.onSide p firstSide (g.face.realization (by decide) y))
    (leftB : d.onSide q secondSide (g.face.realization (by decide) x))
    (rightB : d.onSide q secondSide (g.face.realization (by decide) y)) :
    JoinedIn {z | z ∈ range (g.face.realization (by decide)) ∧
      c.onSide p firstSide z ∧ d.onSide q secondSide z}
      (g.face.realization (by decide) x) (g.face.realization (by decide) y) := by
  refine ⟨(simplexPath x y).map (g.face.realization (by decide)).continuous,fun t => ?_⟩
  exact ⟨⟨simplexPath x y t,rfl⟩,c.onSide_simplexPath p rfl firstSide leftA rightA t,
    d.onSide_simplexPath q same secondSide leftB rightB t⟩

/-- A point of each arc on the chosen side of the other yields a point
in both chosen open halves, by taking their affine midpoint. -/
theorem exists_point_in_two_sides (d : ArcCorners h) (q : Q → Ioo (0 : ℝ) 1) (same : h.face = g.face)
    (firstSide secondSide : Bool) {x y : simplex g.face.base.val}
    (left : c.onSide p firstSide (g.face.realization (by decide) x))
    (right : d.onSide q secondSide (g.face.realization (by decide) y))
    (onB : d.arcHeight q (g.face.realization (by decide) x) = 1)
    (onA : c.arcHeight p (g.face.realization (by decide) y) = 1) :
    ∃ z : simplex g.face.base.val,
      c.onSide p firstSide (g.face.realization (by decide) z) ∧
      d.onSide q secondSide (g.face.realization (by decide) z) := by
  let t : unitInterval := ⟨1 / 2,by norm_num,by norm_num⟩
  have value : (t : ℝ) = 1 / 2 := rfl
  refine ⟨simplexPath x y t,?_,?_⟩
  · have height := c.arcHeight_simplexPath p rfl x y t
    rw [onA,value] at height
    cases firstSide <;> simp only [onSide,Bool.false_eq_true,ite_false,ite_true] at left ⊢ <;>
      linarith only [height,left]
  · have height := d.arcHeight_simplexPath q same x y t
    rw [onB,value] at height
    cases secondSide <;> simp only [onSide,Bool.false_eq_true,ite_false,ite_true] at right ⊢ <;>
      linarith only [height,right]

end ArcCorners

end

end WellNestedWordProblem.Geometry.NormalPattern.NormalType

#print axioms WellNestedWordProblem.Geometry.NormalPattern.NormalType.ArcCorners.joinedIn_two_sides
#print axioms WellNestedWordProblem.Geometry.NormalPattern.NormalType.ArcCorners.exists_point_in_two_sides
