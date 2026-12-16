import WNNormalPatternIdealUncrossing

/-! Two straight chords with boundary endpoints in a barycentric
triangle can meet nontransversely in the interior only on the same line.
When the chord enters the open triangle, that line has exactly the two
chord endpoints on the boundary. -/

namespace WellNestedWordProblem.Geometry.NormalPattern.IdealTriangle.Projective

open Set

noncomputable section

def cornerWeight (p : Coordinates) : Corner → ℝ
  | .zero => p.1
  | .one => p.2.1
  | .infinity => p.2.2

theorem cornerWeight_blend (t : ℝ) (p q : Coordinates) (c : Corner) :
    cornerWeight (blend t p q) c = (1 - t) * cornerWeight p c + t * cornerWeight q c := by
  cases c <;> rfl

structure BoundaryPoint (p : Coordinates) : Prop where
  unit : total p = 1
  nonnegative : ∀ c, 0 ≤ cornerWeight p c
  zeroWeight : ∃ c, cornerWeight p c = 0

private theorem exists_blend_of_det_zero_of_first_ne {p q b : Coordinates}
    (hp : total p = 1) (hq : total q = 1) (hb : total b = 1)
    (ne : q.1 ≠ p.1) (collinear : determinant p q b = 0) :
    ∃ t : ℝ, blend t p q = b := by
  have p3 : p.2.2 = 1 - p.1 - p.2.1 := by unfold total at hp; linarith
  have q3 : q.2.2 = 1 - q.1 - q.2.1 := by unfold total at hq; linarith
  have b3 : b.2.2 = 1 - b.1 - b.2.1 := by unfold total at hb; linarith
  have wedge : (q.1 - p.1) * (b.2.1 - p.2.1) - (q.2.1 - p.2.1) * (b.1 - p.1) = 0 := by
    unfold determinant at collinear
    rw [p3,q3,b3] at collinear
    linear_combination collinear
  let t := (b.1 - p.1) / (q.1 - p.1)
  have nonzero := sub_ne_zero.mpr ne
  have first : t * (q.1 - p.1) = b.1 - p.1 := by
    dsimp [t]
    field_simp
  have second : t * (q.2.1 - p.2.1) = b.2.1 - p.2.1 := by
    apply mul_left_cancel₀ nonzero
    linear_combination (q.2.1 - p.2.1) * first - wedge
  have third : t * (q.2.2 - p.2.2) = b.2.2 - p.2.2 := by
    rw [p3,q3,b3]
    linear_combination -first - second
  refine ⟨t,Prod.ext ?_ (Prod.ext ?_ ?_)⟩
  · change (1-t)*p.1 + t*q.1 = b.1
    linear_combination first
  · change (1-t)*p.2.1 + t*q.2.1 = b.2.1
    linear_combination second
  · change (1-t)*p.2.2 + t*q.2.2 = b.2.2
    linear_combination third

private def cycleWeights (p : Coordinates) : Coordinates := (p.2.1,p.2.2,p.1)

private theorem cycleWeights_total (p : Coordinates) : total (cycleWeights p) = total p := by
  unfold total cycleWeights
  ring

private theorem cycleWeights_det (p q b : Coordinates) :
    determinant (cycleWeights p) (cycleWeights q) (cycleWeights b) = determinant p q b := by
  unfold determinant cycleWeights
  ring

private theorem exists_blend_of_det_zero {p q b : Coordinates}
    (hp : total p = 1) (hq : total q = 1) (hb : total b = 1)
    (ne : p ≠ q) (collinear : determinant p q b = 0) :
    ∃ t : ℝ, blend t p q = b := by
  by_cases first : q.1 ≠ p.1
  · exact exists_blend_of_det_zero_of_first_ne hp hq hb first collinear
  have second : q.2.1 ≠ p.2.1 := by
    intro eq
    have eq₁ := not_not.mp first
    have eq₃ : q.2.2 = p.2.2 := by unfold total at hp hq; linarith
    exact ne (Prod.ext eq₁.symm (Prod.ext eq.symm eq₃.symm))
  obtain ⟨t,eq⟩ := exists_blend_of_det_zero_of_first_ne
    ((cycleWeights_total p).trans hp) ((cycleWeights_total q).trans hq) ((cycleWeights_total b).trans hb)
    (show (cycleWeights q).1 ≠ (cycleWeights p).1 from second) ((cycleWeights_det p q b).trans collinear)
  exact ⟨t,Prod.ext (congrArg (fun z : Coordinates => z.2.2) eq)
    (Prod.ext (congrArg (fun z : Coordinates => z.1) eq) (congrArg (fun z : Coordinates => z.2.1) eq))⟩

/-- A boundary point collinear with a chord entering the open triangle
must be one of its endpoints. -/
theorem eq_endpoint_of_det_zero {p q b : Coordinates}
    (hp : BoundaryPoint p) (hq : BoundaryPoint q) (hb : BoundaryPoint b)
    (cover : ∀ c, 0 < cornerWeight p c ∨ 0 < cornerWeight q c)
    (collinear : determinant p q b = 0) : b = p ∨ b = q := by
  obtain ⟨u,hu⟩ := hp.zeroWeight
  obtain ⟨w,hw⟩ := hq.zeroWeight
  have qu : 0 < cornerWeight q u := (cover u).resolve_left (by rw [hu]; exact lt_irrefl _)
  have pw : 0 < cornerWeight p w := (cover w).resolve_right (by rw [hw]; exact lt_irrefl _)
  have ne : p ≠ q := fun eq => qu.ne' (eq ▸ hu)
  obtain ⟨t,eq⟩ := exists_blend_of_det_zero hp.unit hq.unit hb.unit ne collinear
  have atU := hb.nonnegative u
  rw [← eq,cornerWeight_blend,hu,mul_zero,zero_add] at atU
  have atW := hb.nonnegative w
  rw [← eq,cornerWeight_blend,hw,mul_zero,add_zero] at atW
  have lo : 0 ≤ t := nonneg_of_mul_nonneg_left atU qu
  have hi : 0 ≤ 1 - t := nonneg_of_mul_nonneg_left atW pw
  rcases eq_or_lt_of_le lo with zero | pos
  · exact Or.inl (by simpa [← zero,blend] using eq.symm)
  rcases eq_or_lt_of_le hi with one | rest
  · have t_one : t = 1 := by linarith
    exact Or.inr (by simpa [t_one,blend] using eq.symm)
  obtain ⟨c,hc⟩ := hb.zeroWeight
  have positive : 0 < cornerWeight b c := by
    rw [← eq,cornerWeight_blend]
    rcases cover c with a | b
    · exact add_pos_of_pos_of_nonneg (mul_pos rest a) (mul_nonneg pos.le (hq.nonnegative c))
    · exact add_pos_of_nonneg_of_pos (mul_nonneg rest.le (hp.nonnegative c)) (mul_pos pos b)
  exact (positive.ne' hc).elim

/-- If the first chord enters the open triangle and the two open
chords meet, either the other chord has a common endpoint with it or
the meeting is transverse. -/
theorem shared_endpoint_or_transverse_of_blend_eq {p q b b' : Coordinates} {t u : ℝ}
    (hp : BoundaryPoint p) (hq : BoundaryPoint q) (hb' : BoundaryPoint b')
    (cover : ∀ c, 0 < cornerWeight p c ∨ 0 < cornerWeight q c)
    (ht : t ∈ Ioo 0 1) (hu : u ∈ Ioo 0 1) (meet : blend t p q = blend u b b') :
    b' = p ∨ b' = q ∨
      (determinant p q b * determinant p q b' < 0 ∧ determinant b b' p * determinant b b' q < 0) := by
  by_cases collinear : determinant p q b' = 0
  · rcases eq_endpoint_of_det_zero hp hq hb' cover collinear with same | same
    · exact Or.inl same
    · exact Or.inr (Or.inl same)
  · exact Or.inr (Or.inr (opposite_sides_of_blend_eq _ _ _ _ ht hu meet collinear))

/-- Reparametrizing the side positions preserves the sign of the
product testing whether two chord endpoints are on opposite sides. -/
theorem directed_chordSideProduct_neg_iff (s d e f : DirectedSide) (x y z w : Ioo (0 : ℝ) 1) :
    determinant (directedAffine s x.val) (directedAffine d y.val) (directedAffine e z.val) *
      determinant (directedAffine s x.val) (directedAffine d y.val) (directedAffine f w.val) < 0 ↔
    chordSideProduct (s.point x) (d.point y) (e.point z) (f.point w) < 0 := by
  simp only [chordSideProduct,directed_side_coordinates,mul_neg_iff,
    directed_det_pos_iff s d e x.property y.property z.property,
    directed_det_pos_iff s d f x.property y.property w.property,
    directed_det_neg_iff s d e x.property y.property z.property,
    directed_det_neg_iff s d f x.property y.property w.property]
  rfl

end
end WellNestedWordProblem.Geometry.NormalPattern.IdealTriangle.Projective

#print axioms WellNestedWordProblem.Geometry.NormalPattern.IdealTriangle.Projective.shared_endpoint_or_transverse_of_blend_eq
