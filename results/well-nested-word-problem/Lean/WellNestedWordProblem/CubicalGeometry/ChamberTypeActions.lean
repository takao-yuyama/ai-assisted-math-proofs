import WellNestedWordProblem.CubicalGeometry.ChamberTypeTransport

/-! A symmetry preserving the incident walls permutes their chamber
types. A law invariant under that symmetry assigns equal mass to
corresponding types. -/
namespace WellNestedWordProblem.CubicalGeometry.WallColoring

open MeasureTheory
open scoped Classical

variable {Z : Type} (N : Z→Finset Z) (k : ℕ)

private theorem chamber_type_pull_congr {s t : Finset Z} {f h : Z≃Z} (eq : f=h)
    (fMoves : ∀ x y,y∈N x ↔ f y∈N (f x)) (hMoves : ∀ x y,y∈N x ↔ h y∈N (h x))
    (fMaps : ∀ x∈s,f x∈t) (hMaps : ∀ x∈s,h x∈t) (d : ChamberType N k t) :
    chamberTypePull N k f fMoves fMaps d=chamberTypePull N k h hMoves hMaps d := by
  subst h
  rfl

theorem chamber_type_pull_injective {s t : Finset Z} (f : Z≃Z)
    (moves : ∀ x y,y∈N x ↔ f y∈N (f x))
    (maps : ∀ x∈s,f x∈t) (back : ∀ x∈t,f.symm x∈s) :
    Function.Injective (chamberTypePull N k f moves maps) := by
  let invMoves (x y : Z) : y∈N x ↔ f.symm y∈N (f.symm x) := by
    simpa only [Equiv.apply_symm_apply] using (moves (f.symm x) (f.symm y)).symm
  have inverse (d : ChamberType N k t) :
      chamberTypePull N k f.symm invMoves back (chamberTypePull N k f moves maps d)=d := by
    have comp := chamber_type_pull_trans N k f.symm f invMoves moves back maps d
    have eq : f.symm.trans f=Equiv.refl Z := by ext x; exact f.apply_symm_apply x
    exact comp.trans ((chamber_type_pull_congr N k eq _ (fun _ _=>Iff.rfl) _ (fun _ h=>h) d).trans
      (chamber_type_pull_refl N k d))
  intro a b eq
  exact (inverse a).symm.trans ((congrArg (chamberTypePull N k f.symm invMoves back) eq).trans (inverse b))

theorem chamber_type_measure_transport [Countable Z] {s t : Finset Z}
    (f : Z≃Z) (moves : ∀ x y,y∈N x ↔ f y∈N (f x))
    (maps : ∀ x∈s,f x∈t) (back : ∀ x∈t,f.symm x∈s)
    (μ : ProbabilityMeasure (Z→Fin (k+1))) (invariant : μ.map (InvariantGraphColoring.permute f)=μ)
    (d : ChamberType N k t) :
    μ.toMeasure (chamberType N k s ⁻¹' {chamberTypePull N k f moves maps d}) =
      μ.toMeasure (chamberType N k t ⁻¹' {d}) := by
  let a := chamberTypePull N k f moves maps
  have read : (InvariantGraphColoring.permute f) ⁻¹' (chamberType N k s ⁻¹' {a d})=chamberType N k t ⁻¹' {d} := by
    ext c
    change a (chamberType N k t c)=a d ↔ chamberType N k t c=d
    exact (chamber_type_pull_injective N k f moves maps back).eq_iff
  calc
    μ.toMeasure (chamberType N k s ⁻¹' {a d}) =
        (μ.map (InvariantGraphColoring.permute f)).toMeasure (chamberType N k s ⁻¹' {a d}) := by rw [invariant]
    _ = μ.toMeasure ((InvariantGraphColoring.permute f) ⁻¹' (chamberType N k s ⁻¹' {a d})) :=
      Measure.map_apply (InvariantGraphColoring.permute_continuous f).measurable (isClopen_chamberType_fiber N k s (a d)).2.measurableSet
    _ = _ := by rw [read]

variable {H : Type} [Group H] [MulAction H Z] (s : Finset Z)
variable (moves : ∀ (g : H) x y,y∈N x ↔ g • y∈N (g • x))
variable (maps : ∀ (g : H) x,x∈s → g • x∈s)

@[instance_reducible] def chamberTypeAction : MulAction H (ChamberType N k s) where
  smul g := chamberTypePull N k (MulAction.toPerm g⁻¹) (moves g⁻¹) (maps g⁻¹)
  one_smul t := by
    have eq : MulAction.toPerm ((1:H)⁻¹) = Equiv.refl Z := by ext x; change (1:H)⁻¹ • x=x; simp
    exact (chamber_type_pull_congr N k eq (moves _) (fun _ _=>Iff.rfl) (maps _) (fun _ h=>h) t).trans
      (chamber_type_pull_refl N k t)
  mul_smul g h t := by
    have eq : (MulAction.toPerm (g*h)⁻¹ : Z≃Z)=(MulAction.toPerm g⁻¹).trans (MulAction.toPerm h⁻¹) := by
      ext x
      change (g*h)⁻¹ • x=h⁻¹ • (g⁻¹ • x)
      rw [mul_inv_rev,mul_smul]
    have compose := chamber_type_pull_trans N k (MulAction.toPerm g⁻¹) (MulAction.toPerm h⁻¹)
      (moves g⁻¹) (moves h⁻¹) (maps g⁻¹) (maps h⁻¹) t
    exact (chamber_type_pull_congr N k eq (moves _) _ (maps _) _ t).trans compose.symm

theorem chamber_type_smul (g : H) (c : Z→Fin (k+1)) :
    letI := chamberTypeAction N k s moves maps
    g • chamberType N k s c=chamberType N k s (fun z=>c (g⁻¹ • z)) := rfl

theorem chamber_type_action_measure [Countable Z] (μ : ProbabilityMeasure (Z→Fin (k+1)))
    (invariant : ∀ g : H,μ.map (InvariantGraphColoring.permute (MulAction.toPerm g))=μ)
    (g : H) (t : ChamberType N k s) :
    letI := chamberTypeAction N k s moves maps
    μ.toMeasure (chamberType N k s ⁻¹' {g • t}) =
      μ.toMeasure (chamberType N k s ⁻¹' {t}) :=
  chamber_type_measure_transport N k (MulAction.toPerm g⁻¹) (moves g⁻¹) (maps g⁻¹)
    (fun z hz=>show (g⁻¹)⁻¹ • z∈s by rw [inv_inv]; exact maps g z hz) μ (invariant g⁻¹) t

end WellNestedWordProblem.CubicalGeometry.WallColoring

#print axioms WellNestedWordProblem.CubicalGeometry.WallColoring.chamber_type_action_measure
