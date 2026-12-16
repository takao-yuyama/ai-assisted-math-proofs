import WellNestedWordProblem.RelativeSurfaceMaps.PoweredSurfaceModels

/-! The three boundaries in a standard pair of pants are carried
cyclically by an automorphism. Any two of the boundaries can therefore
be sent to the two free generators, keeping their orientations. -/

namespace WellNestedWordProblem.SurfaceGraph.Model

variable {G H : Type} [Group G] [Group H] {g b : ℕ}

def transportGroup (m : Model G g b) (f : G ≃* H) : Model H g b where
  param := f.monoidHomCongrLeftEquiv.symm.trans m.param
  natural f' k := m.natural (f'.comp f.toMonoidHom) k

theorem transport_boundary (m : Model G g b) (f : G ≃* H) (j : Fin b) :
    (m.transportGroup f).generators.boundary j = f (m.generators.boundary j) := by
  change (m.param ((MonoidHom.id H).comp f.toMonoidHom)).boundary j = _
  rw [MonoidHom.id_comp,m.apply]
  rfl

end WellNestedWordProblem.SurfaceGraph.Model

namespace WellNestedWordProblem.RelativeSurfaceMaps.Relative.Pants

open WellNestedWordProblem.SurfaceGraph WellNestedWordProblem.SurfaceOrientation

abbrev K := FreeGroup Bool

private def left : K := FreeGroup.of true

private def right : K := FreeGroup.of false

def rim : Fin 3 → K
  | 0 => left
  | 1 => right
  | _ => (left * right)⁻¹

private def names : Name 0 2 ≃ Bool where
  toFun
    | .inl (.inl i) => i.elim0
    | .inl (.inr i) => i.elim0
    | .inr i => decide (i = 0)
  invFun b := .inr (if b then 0 else 1)
  left_inv := by rintro ((i | i) | i); exact i.elim0; exact i.elim0; fin_cases i <;> rfl
  right_inv := by intro b; cases b <;> rfl

noncomputable def model : Model K 0 3 :=
  (freeModel 0 2).transportGroup (FreeGroup.freeGroupCongr names)

theorem model_boundary (j : Fin 3) : model.generators.boundary j = rim j := by
  rw [model,Model.transport_boundary]
  change FreeGroup.freeGroupCongr names ((freeBasis 0 2).boundary j) = rim j
  have first (i : Fin 2) : (freeBasis 0 2).boundary i.castSucc = FreeGroup.of (.inr i) := by
    simp [freeBasis,leaveOne,rimGen]
  have last : (freeBasis 0 2).boundary (Fin.last 2) =
      (FreeGroup.of (.inr (0 : Fin 2)) * FreeGroup.of (.inr (1 : Fin 2)))⁻¹ := by
    let f := @FreeGroup.of (Name 0 2)
    change Fin.snoc (α := fun _ => FreeGroup (Name 0 2)) (rimGen f)
      ((letters (pairs f) * edges (rimGen f))⁻¹) (Fin.last 2) = _
    rw [Fin.snoc_last]
    simp [f,letters,clashes,edges,rimGen,List.ofFn_succ]
  fin_cases j
  · change FreeGroup.freeGroupCongr names ((freeBasis 0 2).boundary (0 : Fin 3)) = rim 0
    rw [show (0 : Fin 3) = (0 : Fin 2).castSucc from rfl,first]
    rfl
  · change FreeGroup.freeGroupCongr names ((freeBasis 0 2).boundary (1 : Fin 3)) = rim 1
    rw [show (1 : Fin 3) = (1 : Fin 2).castSucc from rfl,first]
    rfl
  · change FreeGroup.freeGroupCongr names ((freeBasis 0 2).boundary (2 : Fin 3)) = rim 2
    rw [show (2 : Fin 3) = Fin.last 2 from rfl,last,map_inv,map_mul]
    rfl

private def rotateHom : K →* K :=
  FreeGroup.lift fun b => if b then rim 1 else rim 2

private theorem rotateHom_rim (j : Fin 3) :
    rotateHom (rim j) = rim (finRotate 3 j) := by
  fin_cases j
  · change rotateHom (FreeGroup.of true) = rim 1
    simp [rotateHom]
  · change rotateHom (FreeGroup.of false) = rim 2
    simp [rotateHom]
  · change rotateHom ((FreeGroup.of true * FreeGroup.of false)⁻¹) = FreeGroup.of true
    simp [rotateHom,rim,left,right,mul_inv_rev,mul_assoc]

private theorem rotate_triple : rotateHom.comp (rotateHom.comp rotateHom) = MonoidHom.id K := by
  apply FreeGroup.ext_hom
  intro b
  cases b
  · change rotateHom (rotateHom (rotateHom (rim 1))) = rim 1
    rw [rotateHom_rim,rotateHom_rim,rotateHom_rim]
    rfl
  · change rotateHom (rotateHom (rotateHom (rim 0))) = rim 0
    rw [rotateHom_rim,rotateHom_rim,rotateHom_rim]
    rfl

def rotate : MulAut K :=
  rotateHom.toMulEquiv (rotateHom.comp rotateHom) (by rw [MonoidHom.comp_assoc]; exact rotate_triple) rotate_triple

theorem rotate_rim (j : Fin 3) : rotate (rim j) = rim (finRotate 3 j) :=
  rotateHom_rim j

/-- If a boundary is omitted, an automorphism carries each remaining
boundary to one of the two displayed free generators. -/
theorem send_remaining_to_generators (missing : Fin 3) :
    ∃ r : K ≃* K, ∀ j, j ≠ missing → r (rim j) = rim 0 ∨ r (rim j) = rim 1 := by
  fin_cases missing
  · refine ⟨rotate.trans rotate,?_⟩
    intro j other
    fin_cases j
    · exact (other rfl).elim
    · exact Or.inl (by simp only [MulEquiv.trans_apply,rotate_rim]; rfl)
    · exact Or.inr (by simp only [MulEquiv.trans_apply,rotate_rim]; rfl)
  · refine ⟨rotate,?_⟩
    intro j other
    fin_cases j
    · exact Or.inr (rotate_rim 0)
    · exact (other rfl).elim
    · exact Or.inl (rotate_rim 2)
  · refine ⟨MulEquiv.refl _,?_⟩
    intro j other
    fin_cases j
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact (other rfl).elim

end WellNestedWordProblem.RelativeSurfaceMaps.Relative.Pants

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.Relative.Pants.model_boundary
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.Relative.Pants.send_remaining_to_generators
