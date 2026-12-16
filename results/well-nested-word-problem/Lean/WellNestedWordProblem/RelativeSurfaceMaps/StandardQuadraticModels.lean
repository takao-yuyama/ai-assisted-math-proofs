import WellNestedWordProblem.RelativeSurfaceMaps.QuadraticSurfaceBase
import WellNestedWordProblem.RelativeSurfaceMaps.ConjugateSourceRims
import WellNestedWordProblem.RelativeSurfaceMaps.QuadraticFamilies

/-! Independent surface models for a finite labeled family of words
induce an admissible family from an essential quadratic chart. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.Relative

open WellNestedWordProblem.SurfaceGraph WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Seam

variable {X J H I : Type} [Group H] {target : I → H} {word : J → Word X}

/-- A standard orientable surface model for each component, with one
boundary for each original label and control of every boundary reading. -/
structure StandardQuadraticModels (word : J → Word X) where
  V : Type
  [finite : Fintype V]
  genus : V → ℕ
  extra : V → ℕ
  names : ((v : V) × Fin (extra v + 1)) ≃ J
  chart : ∀ v, FreeGroup (Name (genus v) (extra v)) →* FreeGroup X
  retracts : ∀ v, ∃ r : FreeGroup X →* FreeGroup (Name (genus v) (extra v)),
    r.comp (chart v) = MonoidHom.id _
  base : ∀ v, Fin (extra v + 1) → FreeGroup X
  reads : ∀ v j,
    chart v ((freeModel (genus v) (extra v)).generators.boundary j) =
      base v j * (value FreeGroup.of (word (names ⟨v,j⟩)))⁻¹ * (base v j)⁻¹

attribute [instance] StandardQuadraticModels.finite

namespace StandardQuadraticModels

variable (R : StandardQuadraticModels word)

theorem chart_injective (v : R.V) : Function.Injective (R.chart v) := by
  obtain ⟨r,back⟩ := R.retracts v
  exact Function.LeftInverse.injective (DFunLike.congr_fun back)

private def name (v : R.V) (j : Fin (R.extra v + 1)) : J := R.names ⟨v,j⟩

private def baseOn (j : J) : FreeGroup X := R.base (R.names.symm j).1 (R.names.symm j).2

@[simp] private theorem baseOn_name (v : R.V) (j : Fin (R.extra v + 1)) :
    R.baseOn (R.name v j) = R.base v j := by
  unfold baseOn name
  rw [Equiv.symm_apply_apply]

/-- Realize a component as an essential map of standard surface pairs. -/
def surface (f : Hom target (fun j => value FreeGroup.of (word j))) (v : R.V) :
    Surface target := by
  let g := (f.conjugateSourceRims R.baseOn).restrictSource (R.chart v)
    (R.chart_injective v) (R.name v)
    (fun _ _ h => eq_of_heq (Sigma.mk.inj (R.names.injective h)).2)
    (fun _ => false) (other := (freeModel (R.genus v) (R.extra v)).generators.boundary)
    (fun j => by
      simp only [signed,Bool.false_eq_true,ite_false,mul_inv_rev,inv_inv,baseOn_name]
      simpa only [mul_assoc,name] using R.reads v j)
  exact .orient _ _ _ (freeModel (R.genus v) (R.extra v)) g

/-- The boundary labels of the constructed surfaces are exactly the
original labels of the quadratic chart. -/
def surfaceNames (f : Hom target (fun j => value FreeGroup.of (word j))) :
    ((v : R.V) × (R.surface f v).J) ≃ J :=
  R.names

theorem surface_port (f : Hom target (fun j => value FreeGroup.of (word j)))
    (q : (v : R.V) × (R.surface f v).J) :
    (R.surface f q.1).port q.2 = f.port (R.surfaceNames f q) := rfl

theorem surface_degree (f : Hom target (fun j => value FreeGroup.of (word j)))
    (q : (v : R.V) × (R.surface f v).J) :
    (R.surface f q.1).degree q.2 = f.degree (R.surfaceNames f q) := rfl

/-- A single orientable quadratic row is realized by the corresponding
commutator normal form. -/
noncomputable def one (w : Word X) (h : Quadratic w) :
    StandardQuadraticModels (fun _ : Fin 1 => w) where
  V := Unit
  finite := inferInstance
  genus _ := (normalForm w h).pairs.length
  extra _ := 0
  names :=
    { toFun := Sigma.snd
      invFun := fun j => ⟨(),j⟩
      left_inv := by rintro ⟨⟨⟩,j⟩; rfl
      right_inv := fun _ => rfl }
  chart _ := OneBoundary.handlesHom (normalForm w h)
  retracts _ := OneBoundary.handlesHom_retract (normalForm w h)
  base _ _ := 1
  reads _ j := by simpa only [one_mul,inv_one,mul_one] using
    OneBoundary.handlesHom_boundary (normalForm w h) j

end StandardQuadraticModels

/-- Assembling the standard models preserves the common positive
peripheral degree of the original family. -/
noncomputable def QuadraticFamily.toAdmissible (Q : QuadraticFamily target)
    (R : ∀ v, StandardQuadraticModels (Q.piece v).word) : Admissible target where
  V := (v : Q.V) × (R v).V
  finite := inferInstance
  piece p := (R p.1).surface (Q.piece p.1).map p.2
  sheets := Q.sheets
  pos := Q.positive
  uniform i := by
    classical
    let S (v : Q.V) := fun p : (R v).V => (R v).surface (Q.piece v).map p
    let e : ((p : (v : Q.V) × (R v).V) × (S p.1 p.2).J) ≃ ((v : Q.V) × Q.J v) :=
      { toFun := fun ⟨⟨v,p⟩,j⟩ => ⟨v,(R v).surfaceNames (Q.piece v).map ⟨p,j⟩⟩
        invFun := fun ⟨v,j⟩ =>
          let p := ((R v).surfaceNames (Q.piece v).map).symm j
          ⟨⟨v,p.1⟩,p.2⟩
        left_inv := by
          rintro ⟨⟨v,p⟩,j⟩
          let insert (z : (x : (R v).V) × (S v x).J) :
              (p : (x : Q.V) × (R x).V) × (S p.1 p.2).J := ⟨⟨v,z.1⟩,z.2⟩
          exact congrArg insert (((R v).surfaceNames (Q.piece v).map).symm_apply_apply ⟨p,j⟩)
        right_inv := by rintro ⟨v,j⟩; simp }
    let source (q : (p : (v : Q.V) × (R v).V) × (S p.1 p.2).J) : I :=
      (S q.1.1 q.1.2).port q.2
    let dest (q : (v : Q.V) × Q.J v) : I := (Q.piece q.1).map.port q.2
    let sourceWeight (q : (p : (v : Q.V) × (R v).V) × (S p.1 p.2).J) : ℕ :=
      (S q.1.1 q.1.2).degree q.2
    have labels (q) : dest (e q) = source q := by
      rcases q with ⟨⟨v,p⟩,j⟩
      rfl
    change total source sourceWeight i = Q.sheets
    rw [←Q.uniform i,sum_over,sum_over]
    apply Fintype.sum_equiv (restrictEquiv e source dest labels i)
    rintro ⟨⟨⟨v,p⟩,j⟩,hit⟩
    rfl

end WellNestedWordProblem.RelativeSurfaceMaps.Relative

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.Relative.StandardQuadraticModels.surface_port
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.Relative.StandardQuadraticModels.one
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.Relative.QuadraticFamily.toAdmissible
