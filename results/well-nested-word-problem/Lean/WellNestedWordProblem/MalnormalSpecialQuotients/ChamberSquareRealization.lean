import WellNestedWordProblem.MalnormalSpecialQuotients.FaceSquareTracks

/-! A face order with geometric vertex and edge cells is simply
connected once its squares and the vertex paths inside each
face have been realized. -/

namespace WellNestedWordProblem.CubicalGeometry.SquarePaths

variable {V A : Type} [Group A] {B : Graded V} {f : V → V → A}

theorem weighted_append {x y z : V} {a b : A}
    (left : WeightedWalk B f x a y) (right : WeightedWalk B f y b z) :
    WeightedWalk B f x (a*b) z := by
  induction right with
  | nil => simpa using left
  | snoc _ step ih =>
    rw [←mul_assoc]
    exact .snoc ih step

theorem weighted_single {x y : V} (step : B.edge x y) :
    WeightedWalk B f x (f x y) y := by
  simpa only [one_mul] using (WeightedWalk.snoc (WeightedWalk.nil (B := B) (f := f) x) step)

theorem weighted_reverse (closed : Closed B f) {x y : V} {a : A}
    (p : WeightedWalk B f x a y) : WeightedWalk B f y a⁻¹ x := by
  induction p with
  | nil => rw [inv_one]; exact .nil _
  | snoc _ step ih =>
    rw [mul_inv_rev,←closed.inverse step]
    exact weighted_append (weighted_single (B.symm step)) ih

end WellNestedWordProblem.CubicalGeometry.SquarePaths

namespace WellNestedWordProblem.MalnormalSpecialQuotients.FacePotentials

open CategoryTheory WellNestedWordProblem.MalnormalSpecialQuotients.ChamberGluing WellNestedWordProblem.CubicalGeometry.SquarePaths MulOpposite
noncomputable section

variable {C V : Type} [Preorder C] (B : Graded V)

/-- The vertex paths and squares in the lifted face order. -/
structure SquareRealization where
  vertex : V → C
  origin : C → V
  anchor : ∀ c, vertex (origin c) ≤ c
  edgeFace : ∀ {x y}, B.edge x y → C
  edgeFirst : ∀ {x y} (h : B.edge x y), vertex x ≤ edgeFace h
  edgeLast : ∀ {x y} (h : B.edge x y), vertex y ≤ edgeFace h
  reverse : ∀ {x y} (h : B.edge x y), edgeFace (B.symm h) = edgeFace h
  square : ∀ {x y z w} (xy : B.edge x y) (yw : B.edge y w) (xz : B.edge x z) (zw : B.edge z w),
    y ≠ z → x ≠ w → ∃ top,edgeFace xy ≤ top ∧ edgeFace yw ≤ top ∧ edgeFace xz ≤ top ∧ edgeFace zw ≤ top
  corners : ∀ {c d} (h : c ≤ d),
    Relation.EqvGen (fun x y : {v // vertex v ≤ d} => ∃ step : B.edge x.val y.val, edgeFace step ≤ d)
      ⟨origin c,(anchor c).trans h⟩ ⟨origin d,anchor d⟩

variable {B} (M : SquareRealization (C := C) B) {K : Type} [Group K] (r : Reading C K)

def edgeReading (x y : V) : Kᵐᵒᵖ := by
  classical
  exact if step : B.edge x y then spanRead r (M.edgeFirst step) (M.edgeLast step) else 1

theorem edgeReading_eq {x y : V} (step : B.edge x y) :
    edgeReading M r x y = spanRead r (M.edgeFirst step) (M.edgeLast step) := by
  classical
  simp only [edgeReading,dite_eq_left step]

private theorem reverse_span {x y s : C} (first : x ≤ s) (last : y ≤ s) :
    spanRead r last first = (spanRead r first last)⁻¹ := by
  apply unop_injective
  change (r.read first)⁻¹*r.read last = ((r.read last)⁻¹*r.read first)⁻¹
  rw [mul_inv_rev,inv_inv]

private theorem span_read_eq_of_top {x y s t : C} (eq : s = t)
    (xs : x ≤ s) (ys : y ≤ s) (xt : x ≤ t) (yt : y ≤ t) :
    spanRead r xs ys = spanRead r xt yt := by
  subst t
  rfl

theorem edgeReading_closed : Closed B (edgeReading M r) where
  inverse := by
    intro x y h
    rw [edgeReading_eq M r h,edgeReading_eq M r (B.symm h)]
    exact (span_read_eq_of_top r (M.reverse h) (M.edgeFirst (B.symm h))
      (M.edgeLast (B.symm h)) (M.edgeLast h) (M.edgeFirst h)).trans
        (reverse_span r (M.edgeFirst h) (M.edgeLast h))
  square := by
    intro x y z w xy yw xz zw diff₁ diff₂
    obtain ⟨top,one,two,three,four⟩ := M.square xy yw xz zw diff₁ diff₂
    rw [edgeReading_eq M r xy,edgeReading_eq M r yw,edgeReading_eq M r xz,edgeReading_eq M r zw]
    rw [span_read_upper r (M.edgeFirst xy) (M.edgeLast xy) one,
      span_read_upper r (M.edgeFirst yw) (M.edgeLast yw) two,
      span_read_upper r (M.edgeFirst xz) (M.edgeLast xz) three,
      span_read_upper r (M.edgeFirst zw) (M.edgeLast zw) four]
    exact (span_read_composes r ((M.edgeFirst xy).trans one) ((M.edgeLast xy).trans one)
      ((M.edgeLast yw).trans two)).trans
      ((span_read_composes r ((M.edgeFirst xz).trans three) ((M.edgeLast xz).trans three)
        ((M.edgeLast zw).trans four)).symm)

theorem walks_in_face (d : C) {x y : {v // M.vertex v ≤ d}}
    (walk : Relation.EqvGen (fun x y : {v // M.vertex v ≤ d} =>
      ∃ step : B.edge x.val y.val, M.edgeFace step ≤ d) x y) :
    WeightedWalk B (edgeReading M r) x.val (spanRead r x.property y.property) y.val := by
  induction walk with
  | rel x y edge =>
    obtain ⟨step,inc⟩ := edge
    rw [←span_read_upper r (M.edgeFirst step) (M.edgeLast step) inc,←edgeReading_eq M r step]
    exact weighted_single step
  | refl x =>
    have read : spanRead r x.property x.property = 1 := by
      change op ((r.read x.property)⁻¹*r.read x.property) = 1
      simp
    rw [read]
    exact .nil _
  | symm x y _ ih =>
    rw [reverse_span r x.property y.property]
    exact weighted_reverse (edgeReading_closed M r) ih
  | trans x y z _ _ left right =>
    rw [←span_read_composes r x.property y.property z.property]
    exact weighted_append left right

include M in
/-- The weighted square argument produces simple connectivity of
the actual face order. -/
theorem simple_of_square_realization (root : FreeGroupoid C) : Subsingleton (End root) := by
  apply simple_of_square_tracks B M.vertex M.origin M.anchor _ root
  intro K inst r
  refine ⟨edgeReading M r,edgeReading_closed M r,?_⟩
  intro x y h
  have p := walks_in_face M r y (M.corners h)
  change WeightedWalk B (edgeReading M r) (M.origin x)
    (op ((r.read (M.anchor y))⁻¹ * r.read ((M.anchor x).trans h))) (M.origin y) at p
  rw [r.mul (M.anchor x) h] at p
  simpa only [mul_assoc] using p

end
end WellNestedWordProblem.MalnormalSpecialQuotients.FacePotentials

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.FacePotentials.simple_of_square_realization
