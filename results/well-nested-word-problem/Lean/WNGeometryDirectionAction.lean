import WNGeometryCutPretreeQuotient

/-! Homeomorphisms of a continuum act on every coherent point and carry
finite-interval components to finite-interval components. -/
namespace WellNestedWordProblem.Geometry.RayBoundary.CutTree

open Set WellNestedWordProblem.Pretree

variable {X : Type} [TopologicalSpace X]

def cutImage (f : X ≃ₜ X) (p : CutPoint X) : CutPoint X :=
  ⟨f p.val, by
    obtain ⟨A⟩ := p.property
    exact ⟨A.map f⟩⟩

private def pullCut (f : X ≃ₜ X) {p q : X} (eq : f p = q) (A : SingletonCut q) :
    SingletonCut p where
  left := f ⁻¹' A.left
  right := f ⁻¹' A.right
  leftClosed := A.leftClosed.preimage f.continuous
  rightClosed := A.rightClosed.preimage f.continuous
  cover := by rw [← preimage_union, A.cover, preimage_univ]
  seam := by
    rw [← preimage_inter, A.seam]
    ext x
    change f x = q ↔ x = p
    rw [← eq, f.injective.eq_iff]
  leftOnly := by
    obtain ⟨x, hx⟩ := A.leftOnly
    refine ⟨f.symm x, fun contrary => ?_⟩
    change f (f.symm x) ∈ A.right at contrary
    exact hx (f.apply_symm_apply x ▸ contrary)
  rightOnly := by
    obtain ⟨x, hx⟩ := A.rightOnly
    refine ⟨f.symm x, fun contrary => ?_⟩
    change f (f.symm x) ∈ A.left at contrary
    exact hx (f.apply_symm_apply x ▸ contrary)

def directionImage (f : X ≃ₜ X) {p q : X} (eq : f p = q) : Direction p → Direction q :=
  Quotient.map (fun x : Puncture p =>
      (⟨f x.val, fun e => x.property (f.injective (e.trans eq.symm))⟩ : Puncture q))
    (fun {_ _} h A => h (pullCut f eq A))

private theorem directionImage_injective (f : X ≃ₜ X) {p q : X} (eq : f p = q) :
    Function.Injective (directionImage f eq) := by
  have back : f.symm q = p := by rw [← eq, f.symm_apply_apply]
  have undo : Function.LeftInverse (directionImage f.symm back) (directionImage f eq) := by
    intro v
    obtain ⟨x, rfl⟩ := Quotient.exists_rep v
    change Quotient.mk _ (⟨f.symm (f x.val), _⟩ : Puncture p) = Quotient.mk _ x
    exact congrArg (Quotient.mk _) (Subtype.ext (f.symm_apply_apply x.val))
  exact undo.injective

private theorem distinctPreimages (f : X ≃ₜ X) {p q : CutPoint X} (ne : p ≠ q) :
    cutImage f.symm p ≠ cutImage f.symm q :=
  fun eq => ne (Subtype.ext (f.symm.injective (congrArg Subtype.val eq)))

private theorem directionImage_toward (f : X ≃ₜ X) {p q : CutPoint X} (ne : p ≠ q) :
    directionImage f (f.apply_symm_apply p.val) (toward (distinctPreimages f ne)) = toward ne := by
  apply congrArg (Quotient.mk (directionSetoid p.val))
  exact Subtype.ext (f.apply_symm_apply q.val)

private def imageValues (f : X ≃ₜ X) (v : Completion X) (p : CutPoint X) : Option (Direction p.val) :=
  (v.val (cutImage f.symm p)).map (directionImage f (f.apply_symm_apply p.val))

def pointImage (f : X ≃ₜ X) (v : Completion X) : Completion X :=
  ⟨imageValues f v, by
    intro p q ne
    rcases v.property (distinctPreimages f ne) with first | second
    · left
      unfold imageValues
      rw [first]
      exact congrArg some (directionImage_toward f ne)
    · right
      unfold imageValues
      rw [second]
      exact congrArg some (directionImage_toward f (Ne.symm ne))⟩

theorem pointImage_one (v : Completion X) : pointImage (1 : X ≃ₜ X) v = v := by
  apply Subtype.ext
  apply funext
  intro p
  change Option.map (directionImage (1 : X ≃ₜ X) rfl) (v.val p) = v.val p
  cases hv : v.val p with
  | none => rfl
  | some d =>
    obtain ⟨r, rfl⟩ := Quotient.exists_rep d
    rfl

theorem pointImage_mul (f g : X ≃ₜ X) (v : Completion X) :
    pointImage (f * g) v = pointImage f (pointImage g v) := by
  apply Subtype.ext
  apply funext
  intro p
  change Option.map _ (v.val (cutImage g.symm (cutImage f.symm p))) =
    Option.map _ (Option.map _ (v.val (cutImage g.symm (cutImage f.symm p))))
  cases v.val (cutImage g.symm (cutImage f.symm p)) with
  | none => rfl
  | some d =>
    obtain ⟨r, rfl⟩ := Quotient.exists_rep d
    rfl

theorem pointImage_boundaryPoint [ConnectedSpace X] (f : X ≃ₜ X) (x : X) :
    pointImage f (boundaryPoint x) = boundaryPoint (f x) := by
  classical
  apply Subtype.ext
  apply funext
  intro p
  change Option.map _ (pointValue x (cutImage f.symm p)) = pointValue (f x) p
  by_cases eq : x = f.symm p.val
  · have hit : f x = p.val := eq ▸ f.apply_symm_apply p.val
    have src : x = (cutImage f.symm p).val := eq
    simp only [pointValue, dite_eq_left src, dite_eq_left hit]
    rfl
  · have out : f x ≠ p.val := fun h => eq (f.injective (h.trans (f.apply_symm_apply p.val).symm))
    have src : x ≠ (cutImage f.symm p).val := eq
    simp only [pointValue, dite_eq_right src, dite_eq_right out]
    rfl

private theorem starBetween_image {A B : Type*} {f : A → B} (inj : Function.Injective f)
    {a b c : Option A} (h : StarBetween a b c) :
    StarBetween (a.map f) (b.map f) (c.map f) := by
  refine ⟨fun e => congrArg (Option.map f) (h.1 ?_), ?_⟩
  · cases a <;> cases c <;> simp_all
    exact inj e
  · exact h.2.imp (congrArg (Option.map f))
      (fun e => e.imp (congrArg (Option.map f)) (congrArg (Option.map f)))

theorem pointImage_between {a b c : Completion X} (f : X ≃ₜ X) (h : Point.Between toward a b c) :
    Point.Between toward (pointImage f a) (pointImage f b) (pointImage f c) := by
  intro p
  apply starBetween_image (directionImage_injective f (f.apply_symm_apply p.val))
  exact h (cutImage f.symm p)

def pointEquiv (f : X ≃ₜ X) : Completion X ≃ Completion X where
  toFun := pointImage f
  invFun := pointImage f.symm
  left_inv x := by
    rw [← pointImage_mul, show f.symm * f = 1 from inv_mul_cancel f, pointImage_one]
  right_inv x := by
    rw [← pointImage_mul, show f * f.symm = 1 from mul_inv_cancel f, pointImage_one]

theorem support_image [ConnectedSpace X] (f : X ≃ₜ X) {v : Completion X} {x : X}
    (support : Supports v x) : Supports (pointImage f v) (f x) := by
  apply (supports_iff_agrees _ _).mpr
  intro p ne
  have pre : x ≠ (cutImage f.symm p).val :=
    fun h => ne (congrArg f h |>.trans (f.apply_symm_apply p.val))
  have eq : (pointImage f v).val p = (pointImage f (boundaryPoint x)).val p := by
    change Option.map _ (v.val (cutImage f.symm p)) =
      Option.map _ (pointValue x (cutImage f.symm p))
    rw [support_agrees support _ pre]
  rw [pointImage_boundaryPoint] at eq
  exact eq

theorem pointImage_pow_fixed {f : X ≃ₜ X} {v : Completion X} (fixed : pointImage f v = v)
    (n : ℕ) : pointImage (f^n) v = v := by
  induction n with
  | zero => rw [pow_zero, pointImage_one]
  | succ n ih => rw [pow_succ, pointImage_mul, fixed, ih]

theorem image_interval (f : X ≃ₜ X) (a b : Completion X) :
    pointImage f '' Point.interval toward a b = Point.interval toward (pointImage f a) (pointImage f b) := by
  ext p
  constructor
  · rintro ⟨q, inI, rfl⟩
    exact pointImage_between f inI
  · intro inI
    have h := pointImage_between f.symm inI
    change Point.Between toward ((pointEquiv f).symm (pointEquiv f a)) ((pointEquiv f).symm p)
      ((pointEquiv f).symm (pointEquiv f b)) at h
    rw [(pointEquiv f).symm_apply_apply, (pointEquiv f).symm_apply_apply] at h
    exact ⟨(pointEquiv f).symm p, h, (pointEquiv f).apply_symm_apply p⟩

theorem pointImage_preserves_adj [ConnectedSpace X] (f : X ≃ₜ X) {a b : Completion X}
    (edge : (pretree (X := X)).graph.Adj a b) :
    (pretree (X := X)).graph.Adj (pointImage f a) (pointImage f b) := by
  refine ⟨(pointEquiv f).injective.ne edge.1, ?_⟩
  change Point.interval toward (pointImage f a) (pointImage f b) ⊆ {pointImage f a, pointImage f b}
  rw [← image_interval]
  rintro _ ⟨v, hv, rfl⟩
  exact (edge.2 hv).imp (congrArg (pointImage f)) (congrArg (pointImage f))

#print axioms pointImage_mul
#print axioms pointImage_boundaryPoint
#print axioms support_image
#print axioms pointImage_pow_fixed
#print axioms image_interval
#print axioms pointImage_preserves_adj

end WellNestedWordProblem.Geometry.RayBoundary.CutTree
