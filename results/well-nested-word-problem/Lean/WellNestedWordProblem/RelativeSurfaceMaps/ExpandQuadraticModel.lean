import WellNestedWordProblem.RelativeSurfaceMaps.StandardModelChanges
import WellNestedWordProblem.RelativeSurfaceMaps.SplitAtChosenBoundary
import WellNestedWordProblem.RelativeSurfaceMaps.SplitBoundaryNames

/-! A paired-letter contraction of two labeled rows can be reversed
on the single component meeting the contracted boundary. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.Relative.StandardQuadraticModels

open WellNestedWordProblem.SurfaceGraph WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.OpenSurface

variable {X J : Type}

private def drop (a : X) [DecidableEq X] : FreeGroup X →* FreeGroup (Polygon.Other a) :=
  FreeGroup.lift fun x => if h : x = a then 1 else FreeGroup.of ⟨x,h⟩

private theorem drop_inclusion (a : X) [DecidableEq X] :
    (drop a).comp (otherInclusion a) = MonoidHom.id _ := by
  apply FreeGroup.ext_hom
  intro x
  change drop a (FreeGroup.lift (FreeGroup.of ∘ Subtype.val) (FreeGroup.of x)) = _
  rw [FreeGroup.lift_apply_of]
  change FreeGroup.lift _ (FreeGroup.of x.val) = FreeGroup.of x
  rw [FreeGroup.lift_apply_of]
  simp only [dite_eq_right x.property]

private theorem include_trim (a : X) (w : Word X) (away : ¬ uses w a) :
    otherInclusion a (value FreeGroup.of (trim a w)) = value FreeGroup.of w := by
  rw [←val_map]
  have eq : otherInclusion a ∘ FreeGroup.of = FreeGroup.of ∘ Subtype.val :=
    funext (fun _ => FreeGroup.lift_apply_of)
  rw [eq]
  exact trim_value FreeGroup.of a w away

/-- The original rows, with the reinserted boundary assigned a fresh label. -/
def expandedRows [DecidableEq J] (a : Lit X) (u v : Word X) (w : J → Word X) (root : J) :
    J ⊕ PUnit → Word X
  | .inl j => if j = root then a :: u else w j
  | .inr _ => flip a :: v

/-- The input after contracting the two distinguished boundaries. -/
noncomputable def contractedRows [DecidableEq J] (a : Lit X) (u v : Word X) (w : J → Word X)
    (root : J) (j : J) : Word (Polygon.Other a.1) :=
  if j = root then trim a.1 (u ++ v) else trim a.1 (w j)

private def oneComponent {g b : ℕ} {w : Fin (b+1) → Word X}
    (f : FreeGroup (Name g b) →* FreeGroup X)
    (retraction : ∃ r : FreeGroup X →* FreeGroup (Name g b),r.comp f = MonoidHom.id _)
    (turn : Fin (b+1) → FreeGroup X)
    (reads : ∀ j, f ((freeModel g b).generators.boundary j) =
      turn j * (value FreeGroup.of (w j))⁻¹ * (turn j)⁻¹) :
    StandardQuadraticModels w where
  V := Unit
  finite := inferInstance
  genus _ := g
  extra _ := b
  names :=
    { toFun := Sigma.snd
      invFun := fun j => ⟨(),j⟩
      left_inv := by rintro ⟨⟨⟩,j⟩; rfl
      right_inv := fun _ => rfl }
  chart _ := f
  retracts _ := retraction
  base _ := turn
  reads _ := reads

/-- Reverse a dual-edge contraction of two distinct rows while
retaining all other rows and all component retractions. -/
theorem expand_paired_rows [DecidableEq J] (a : Lit X) (u v : Word X) (w : J → Word X)
    (root : J) (away : ¬ uses (u ++ v) a.1) (outside : ∀ j, j ≠ root → ¬ uses (w j) a.1)
    (R : StandardQuadraticModels (contractedRows a u v w root)) :
    Nonempty (StandardQuadraticModels (expandedRows a u v w root)) := by
  classical
  let p := R.names.symm root
  let c := p.1
  let m := p.2
  let g := R.genus c
  let b := R.extra c
  have pivot : R.names ⟨c,m⟩ = root := R.names.apply_symm_apply _
  have other_site {d : R.V} {i : Fin (R.extra d+1)} (h : d ≠ c) :
      R.names ⟨d,i⟩ ≠ root := by
    intro eq
    exact h (congrArg Sigma.fst (R.names.injective (eq.trans pivot.symm)))
  have other_rim {i : Fin (b+1)} (h : i ≠ m) : R.names ⟨c,i⟩ ≠ root := by
    intro eq
    exact h (eq_of_heq (Sigma.mk.inj (R.names.injective (eq.trans pivot.symm))).2)
  let N := extendedBoundaryNames R.names c m
  let L := (d : {d : R.V // d ≠ c}) × Fin (R.extra d.val+1)
  let orig := expandedRows a u v w root
  let R₀ : StandardQuadraticModels (fun x : L =>
      contractedRows a u v w root (R.names ⟨x.1.val,x.2⟩)) :=
    { V := {d : R.V // d ≠ c}
      finite := inferInstance
      genus d := R.genus d.val
      extra d := R.extra d.val
      names := Equiv.refl _
      chart d := R.chart d.val
      retracts d := R.retracts d.val
      base d := R.base d.val
      reads d := R.reads d.val }
  let A : StandardQuadraticModels (fun x : L => orig (N (.inl x))) :=
    R₀.mapAlphabet (otherInclusion a.1) (drop a.1) (drop_inclusion a.1) (fun ⟨d,i⟩ => by
      have different := other_site (i := i) d.property
      rw [extended_boundary_names_outside]
      unfold orig
      simp only [contractedRows,expandedRows,ite_eq_right different]
      exact include_trim a.1 _ (outside _ different))
  obtain ⟨r,back⟩ := R.retracts c
  have merged : R.chart c ((freeModel g b).generators.boundary m) =
      R.base c m * (value FreeGroup.of (trim a.1 (u++v)))⁻¹ * (R.base c m)⁻¹ := by
    have at_root : contractedRows a u v w root root = trim a.1 (u ++ v) := by
      simp [contractedRows]
    have h := R.reads c m
    rw [pivot,at_root] at h
    exact h
  obtain ⟨f,retraction,ordinary,⟨s,inserted⟩,⟨t,last⟩⟩ :=
    split_quadratic_at a u v away (R.chart c) r back m (R.base c m) merged
  have each (i : Fin (b+2)) : ∃ k : FreeGroup X,
      f ((freeModel g (b+1)).generators.boundary i) = k *
        (value FreeGroup.of (orig (N (.inr i))))⁻¹ * k⁻¹ := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · refine ⟨t,?_⟩
      dsimp only [orig,N,b]
      rw [extended_boundary_names_last,pivot]
      simpa [expandedRows] using last
    · refine Fin.lastCases ?_ (fun q => ?_) j
      · refine ⟨s,?_⟩
        dsimp only [orig,N,b]
        rw [extended_boundary_names_inserted]
        exact inserted
      · let j₀ := m.succAbove q
        have different := other_rim (m.succAbove_ne q)
        refine ⟨otherInclusion a.1 (R.base c j₀),?_⟩
        dsimp only [orig,N,b]
        rw [extended_boundary_names_ordinary,ordinary,R.reads,map_mul,map_mul,map_inv,map_inv]
        simp only [expandedRows,contractedRows,ite_eq_right different]
        rw [include_trim a.1 _ (outside _ different)]
  choose turn reads using each
  let D : StandardQuadraticModels (fun i : Fin (b+2) => orig (N (.inr i))) :=
    oneComponent f retraction turn reads
  let M := A.sum D
  refine ⟨M.conjugateRows N.symm (fun _ => 1) ?_⟩
  intro j
  have same (i : L ⊕ Fin (b+2)) :
      Sum.elim (fun x => orig (N (.inl x))) (fun x => orig (N (.inr x))) i = orig (N i) := by
    cases i <;> rfl
  rw [same,N.apply_symm_apply,one_mul,inv_one,mul_one]

end WellNestedWordProblem.RelativeSurfaceMaps.Relative.StandardQuadraticModels

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.Relative.StandardQuadraticModels.expand_paired_rows
