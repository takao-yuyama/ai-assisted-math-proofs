import WNGeometrySchreierFiniteCuts

/-! Left translation between the right cosets of conjugate cyclic subgroups. -/

namespace WellNestedWordProblem.Geometry.Schreier

attribute [local instance] WNPlane.projectInstance

variable {G : Type} [Group G] {a b : G}

private theorem cyclic_rightRel_iff (a x y : G) :
    (letI := Electric.Combing.toGroup G; (QuotientGroup.rightRel (Subgroup.zpowers a)).r x y) ↔
      y * x⁻¹ ∈ Subgroup.zpowers a := by
  have groupEq : Electric.Combing.toGroup G = (inferInstance : Group G) := Group.ext rfl
  have relEq := congrArg (fun inst : Group G => letI := inst
    (QuotientGroup.rightRel (Subgroup.zpowers a)).r x y) groupEq
  exact relEq.to_iff.trans QuotientGroup.rightRel_apply

private def leftTranslateCoset (g : G)
    (compatible : ∀ z, z ∈ Subgroup.zpowers b ↔ g * z * g⁻¹ ∈ Subgroup.zpowers a) :
    Vertex b → Vertex a :=
  Quotient.lift (fun x => vertex a (g*x)) fun x y same => by
    apply Quotient.sound
    have old := (cyclic_rightRel_iff b x y).mp same
    apply (cyclic_rightRel_iff a (g*x) (g*y)).mpr
    have equal : (g*y) * (g*x)⁻¹ = g * (y*x⁻¹) * g⁻¹ := by group
    rw [equal]
    exact (compatible _).mp old

/-- Left translation identifies the coset sheets when it conjugates the
two cyclic subgroups. -/
def conjugateSheetEquiv (g : G)
    (compatible : (Subgroup.zpowers b).map (MulAut.conj g).toMonoidHom = Subgroup.zpowers a) :
    Vertex b ≃ Vertex a := by
  have forward (z : G) : z ∈ Subgroup.zpowers b ↔ g * z * g⁻¹ ∈ Subgroup.zpowers a := by
    rw [← compatible]
    exact (Subgroup.mem_map_iff_mem (MulAut.conj g).injective).symm
  have backward (z : G) : z ∈ Subgroup.zpowers a ↔ g⁻¹ * z * g⁻¹⁻¹ ∈ Subgroup.zpowers b := by
    rw [inv_inv]
    have cancel : g * (g⁻¹ * z * g) * g⁻¹ = z := by group
    have reversed := (forward (g⁻¹ * z * g)).symm
    rwa [cancel] at reversed
  refine ⟨leftTranslateCoset g forward,leftTranslateCoset g⁻¹ backward,?_,?_⟩
  · intro x
    induction x using Quotient.inductionOn with
    | _ x => exact congrArg (vertex b) (inv_mul_cancel_left g x)
  · intro x
    induction x using Quotient.inductionOn with
    | _ x => exact congrArg (vertex a) (mul_inv_cancel_left g x)

theorem conjugateSheetEquiv_vertex (g : G)
    (compatible : (Subgroup.zpowers b).map (MulAut.conj g).toMonoidHom = Subgroup.zpowers a) (x : G) :
    conjugateSheetEquiv g compatible (vertex b x) = vertex a (g*x) := rfl

theorem conjugateSheetEquiv_rightTranslate (g : G)
    (compatible : (Subgroup.zpowers b).map (MulAut.conj g).toMonoidHom = Subgroup.zpowers a)
    (k : G) (x : Vertex b) :
    conjugateSheetEquiv g compatible (rightTranslate b k x) =
      rightTranslate a k (conjugateSheetEquiv g compatible x) := by
  induction x using Quotient.inductionOn with
  | _ x => exact congrArg (vertex a) (mul_assoc g x k).symm

end WellNestedWordProblem.Geometry.Schreier
