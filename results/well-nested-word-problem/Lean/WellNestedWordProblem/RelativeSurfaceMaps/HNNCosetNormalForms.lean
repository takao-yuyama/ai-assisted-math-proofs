import Mathlib.GroupTheory.HNNExtension

/-! The Bass–Serre vertex cosets of an HNN extension are determined by
the tail of the normal form of an inverse representative. Multiplying
by a stable letter either prepends one entry or removes the first. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.HNNTree

open HNNExtension

variable {G : Type} [Group G] {A B : Subgroup G} (φ : A ≃* B)

abbrev Base := (HNNExtension.of : G →* HNNExtension G A B φ).range
abbrev Vertex := HNNExtension G A B φ ⧸ Base φ

def vertex (x : HNNExtension G A B φ) : Vertex φ := QuotientGroup.mk x

theorem vertex_eq {x y : HNNExtension G A B φ} :
    vertex φ x = vertex φ y ↔ x⁻¹ * y ∈ Base φ := by
  exact ⟨fun h => QuotientGroup.leftRel_apply.mp (Quotient.exact h),
    fun h => Quotient.sound (QuotientGroup.leftRel_apply.mpr h)⟩

variable (d : NormalWord.TransversalPair G A B)

noncomputable def word (x : HNNExtension G A B φ) : NormalWord d :=
  x⁻¹ • NormalWord.empty

@[simp] theorem word_prod (x : HNNExtension G A B φ) : (word φ d x).prod φ = x⁻¹ := by
  simp [word, NormalWord.prod_smul]

private theorem read_of_equivalent (x y : HNNExtension G A B φ)
    (equal : x⁻¹ * y ∈ Base φ) : (word φ d x).toList = (word φ d y).toList := by
  obtain ⟨a,ha⟩ := equal
  have inverse : x⁻¹ = (HNNExtension.of a : HNNExtension G A B φ) * y⁻¹ := by
    rw [ha, mul_assoc, mul_inv_cancel, mul_one]
  dsimp only [word]
  rw [inverse, mul_smul, NormalWord.of_smul_eq_smul, NormalWord.group_smul_toList]

noncomputable def labels : Vertex φ → List (ℤˣ × G) :=
  Quotient.lift (fun x => (word φ d x).toList)
    (fun x y related => read_of_equivalent φ d x y (QuotientGroup.leftRel_apply.mp related))

@[simp] theorem labels_vertex (x : HNNExtension G A B φ) :
    labels φ d (vertex φ x) = (word φ d x).toList := rfl

@[simp] theorem labels_root : labels φ d (vertex φ 1) = [] := by
  simp [word, NormalWord.empty]

theorem labels_injective : Function.Injective (labels φ d) := by
  intro v w
  refine Quotient.inductionOn₂ v w (fun x y => ?_)
  change labels φ d (vertex φ x) = labels φ d (vertex φ y) → vertex φ x = vertex φ y
  intro eq
  let a := (word φ d x).head * (word φ d y).head⁻¹
  have equal : word φ d x = a • word φ d y :=
    NormalWord.ext (by simp [a, mul_assoc]) (by simpa only [labels_vertex, NormalWord.group_smul_toList] using eq)
  have prod := congrArg (fun z : NormalWord d => z.prod φ) equal
  rw [word_prod, NormalWord.prod_group_smul, word_prod] at prod
  apply (vertex_eq φ).mpr
  refine ⟨a,?_⟩
  rw [prod, mul_assoc, inv_mul_cancel, mul_one]

theorem labels_cancel {u : ℤˣ} {w : NormalWord d} (cancel : NormalWord.Cancels u w) :
    (NormalWord.unitsSMul φ u w).toList = w.toList.tail := by
  rw [NormalWord.unitsSMul, dite_eq_left cancel]
  cases w using NormalWord.consRecOn with
  | ofGroup g => simp [NormalWord.Cancels] at cancel
  | cons g v r h k ih => simp [NormalWord.unitsSMulWithCancel]

theorem labels_extend {u : ℤˣ} {w : NormalWord d} (extend : ¬ NormalWord.Cancels u w) :
    ∃ a : G, (NormalWord.unitsSMul φ u w).toList = (u,a) :: w.toList := by
  rw [NormalWord.unitsSMul, dite_eq_right extend]
  exact ⟨_,rfl⟩

theorem word_step (x : HNNExtension G A B φ) (a : G) (u : ℤˣ) :
    word φ d (x * HNNExtension.of a * HNNExtension.t ^ (u : ℤ)) =
      NormalWord.unitsSMul φ (-u) (a⁻¹ • word φ d x) := by
  rw [← NormalWord.t_pow_smul_eq_unitsSMul (φ := φ), ← NormalWord.of_smul_eq_smul (φ := φ)]
  simp [word, mul_smul, mul_inv_rev]

theorem coset_step (x : HNNExtension G A B φ) (a : G) (u : ℤˣ) :
    let rows := labels φ d (vertex φ x)
    let next := labels φ d (vertex φ (x * HNNExtension.of a * HNNExtension.t ^ (u : ℤ)))
    (rows ≠ [] ∧ next = rows.tail) ∨ ∃ b : G, next = (-u,b) :: rows := by
  dsimp only
  rw [labels_vertex, labels_vertex, word_step]
  let w := a⁻¹ • word φ d x
  by_cases h : NormalWord.Cancels (-u) w
  · have nonempty : (word φ d x).toList ≠ [] := by
      intro eq
      have ends := h.2
      simp [w,eq] at ends
    exact Or.inl ⟨nonempty, labels_cancel φ d h⟩
  · exact Or.inr (labels_extend φ d h)

theorem lower_step (x : HNNExtension G A B φ) (nonempty : labels φ d (vertex φ x) ≠ []) :
    ∃ (a : G) (u : ℤˣ),
      labels φ d (vertex φ (x * HNNExtension.of a * HNNExtension.t ^ (u : ℤ))) =
        (labels φ d (vertex φ x)).tail := by
  let a := (word φ d x).head
  obtain ⟨p, ps, hp⟩ := List.exists_cons_of_ne_nil nonempty
  refine ⟨a,p.1,?_⟩
  rw [labels_vertex, word_step]
  have h : NormalWord.Cancels (-p.1) (a⁻¹ • word φ d x) := by
    refine ⟨?_,?_⟩
    · simp [a]
    · simp only [NormalWord.group_smul_toList, neg_neg]
      change (labels φ d (vertex φ x)).head?.map Prod.fst = some p.1
      rw [hp]
      rfl
  exact labels_cancel φ d h

end WellNestedWordProblem.RelativeSurfaceMaps.HNNTree

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.HNNTree.labels_injective
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.HNNTree.lower_step
