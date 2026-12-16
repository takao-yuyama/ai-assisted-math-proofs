import WellNestedWordProblem.RelativeSurfaceMaps.SurfaceMaps
import WNSurfaceGraphPolygonRetract
import WNSurfaceGraphFreePiece

/-! The orientable one-boundary case of realizing an essential
quadratic chart by a standard compact surface model. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.Relative

open WellNestedWordProblem.SurfaceGraph WellNestedWordProblem.SurfaceGraph.Polygon

variable {H K L I J Q : Type} [Group H] [Group K] [Group L]
variable {target : I → H} {rim : J → K} {other : Q → L}

/-- Restrict the source group and boundary indexing, allowing each
source boundary to be reversed. Essentiality survives this operation. -/
def Hom.restrictSource (f : Hom target rim) (e : L →* K) (faithful : Function.Injective e)
    (name : Q → J) (unique : Function.Injective name) (orientation : Q → Bool)
    (edge : ∀ j, e (other j) = signed (orientation j) (rim (name j))) :
    Hom target other where
  hom := f.hom.comp e
  faithful := f.faithful.comp faithful
  port := f.port ∘ name
  degree := f.degree ∘ name
  positive := fun j => f.positive (name j)
  sign j := if orientation j then f.sign (name j) else !(f.sign (name j))
  turn := f.turn ∘ name
  reads j := by
    change f.hom (e (other j)) = f.turn (name j) *
      signed (if orientation j then f.sign (name j) else !(f.sign (name j)))
        (target (f.port (name j))) ^ f.degree (name j) * (f.turn (name j))⁻¹
    rw [edge,← signed_map]
    cases orientation j
    · simp only [Bool.false_eq_true,ite_false,signed,f.reads,mul_inv_rev,inv_inv]
      cases f.sign (name j) <;> simp [mul_assoc]
    · simpa only [ite_true,signed] using f.reads (name j)
  essential i j x same hit := by
    obtain ⟨eq,inside⟩ := f.essential (name i) (name j) (e x) same hit
    have belongs : e x ∈ Subgroup.zpowers (e (other j)) := by
      rw [edge]
      cases b : orientation j <;> simpa only [signed,b,ite_true,ite_false,Bool.false_eq_true,
        Subgroup.zpowers_inv] using inside
    obtain ⟨n,read⟩ := Subgroup.mem_zpowers_iff.mp belongs
    exact ⟨unique eq,Subgroup.mem_zpowers_iff.mpr ⟨n,faithful ((map_zpow e _ _).trans read)⟩⟩

namespace OneBoundary

open WellNestedWordProblem.SurfaceOrientation

variable {X : Type} {w : Word X} (n : Normal w)

private def generator : Name n.pairs.length 0 → FreeGroup X :=
  let pairs := assigned n.pairs (n.change.sub FreeGroup.of)
  fun
  | .inl (.inl i) => (pairs i).1
  | .inl (.inr i) => (pairs i).2
  | .inr i => i.elim0

/-- The handle generators of an orientable normal form embed in the
free group before imposing its boundary relation. -/
def handlesHom : FreeGroup (Name n.pairs.length 0) →* FreeGroup X :=
  FreeGroup.lift (generator n)

theorem handlesHom_retract : ∃ r : FreeGroup X →* FreeGroup (Name n.pairs.length 0),
    r.comp (handlesHom n) = MonoidHom.id _ := by
  classical
  let g := n.pairs.length
  let z (i : Fin g) : FreeGroup (Name g 0) × FreeGroup (Name g 0) :=
    (FreeGroup.of (.inl (.inl i)),FreeGroup.of (.inl (.inr i)))
  let p := paint n.pairs z
  let f := FreeGroup.lift (n.change.sub.symm p)
  have reads : f ∘ n.change.sub FreeGroup.of = p := by
    rw [← n.change.natural]
    have eq : f ∘ FreeGroup.of = n.change.sub.symm p := by funext i; exact FreeGroup.lift_apply_of
    rw [eq,n.change.sub.apply_symm_apply]
  have coords (i : Fin g) :
      (f ((assigned n.pairs (n.change.sub FreeGroup.of) i).1),
        f ((assigned n.pairs (n.change.sub FreeGroup.of) i).2)) = z i := by
    change assigned n.pairs (f ∘ n.change.sub FreeGroup.of) i = z i
    rw [reads,painted _ n.simple z]
  have back : f.comp (handlesHom n) = MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    rintro ((i|i)|i)
    · change f (FreeGroup.lift (generator n) (FreeGroup.of (.inl (.inl i)))) = _
      rw [FreeGroup.lift_apply_of]
      exact congrArg Prod.fst (coords i)
    · change f (FreeGroup.lift (generator n) (FreeGroup.of (.inl (.inr i)))) = _
      rw [FreeGroup.lift_apply_of]
      exact congrArg Prod.snd (coords i)
    · exact i.elim0
  exact ⟨f,back⟩

theorem handlesHom_injective : Function.Injective (handlesHom n) := by
  obtain ⟨r,back⟩ := handlesHom_retract n
  exact Function.LeftInverse.injective (DFunLike.congr_fun back)

private theorem free_boundary (g : ℕ) (j : Fin 1) :
    (freeModel g 0).generators.boundary j =
      (letters (pairs (FreeGroup.of : Name g 0 → FreeGroup (Name g 0))))⁻¹ := by
  have j_last : j = Fin.last 0 := Subsingleton.elim _ _
  subst j
  change (freeBasis g 0).boundary (Fin.last 0) = _
  change Fin.snoc (α := fun _ => FreeGroup (Name g 0)) (rimGen FreeGroup.of)
    ((letters (pairs FreeGroup.of) * edges (rimGen FreeGroup.of))⁻¹) (Fin.last 0) = _
  rw [Fin.snoc_last]
  simp [edges]

theorem handlesHom_boundary (j : Fin 1) :
    handlesHom n ((freeModel n.pairs.length 0).generators.boundary j) = (value FreeGroup.of w)⁻¹ := by
  rw [free_boundary,map_inv]
  apply congrArg Inv.inv
  rw [n.correct]
  let f := handlesHom n
  have handle : (pairMap f ∘ pairs FreeGroup.of) = assigned n.pairs (n.change.sub FreeGroup.of) := by
    funext i
    change (FreeGroup.lift (generator n) (FreeGroup.of (.inl (.inl i))),
      FreeGroup.lift (generator n) (FreeGroup.of (.inl (.inr i)))) = _
    simp only [FreeGroup.lift_apply_of]
    rfl
  change f (letters (pairs FreeGroup.of)) = handles n.pairs (n.change.sub FreeGroup.of)
  rw [map_letters,handle]
  change clashes (List.ofFn (assigned n.pairs (n.change.sub FreeGroup.of))) =
    clashes (n.pairs.map (fun s => (n.change.sub FreeGroup.of s.1,n.change.sub FreeGroup.of s.2)))
  rw [sample]

variable {H I : Type} [Group H] {target : I → H}

/-- A standard compact orientable surface realizes an essential
one-row orientable quadratic map with the original boundary degree. -/
noncomputable def surface (w : Word X) (quadratic : Quadratic w)
    (f : Hom target (fun _ : Fin 1 => value FreeGroup.of w)) : Surface target := by
  let n := normalForm w quadratic
  exact .orient n.pairs.length 0 _ (freeModel n.pairs.length 0)
    (f.restrictSource (handlesHom n) (handlesHom_injective n) id Function.injective_id
      (fun _ => false) (fun j => handlesHom_boundary n j))

theorem surface_carries (w : Word X) (quadratic : Quadratic w)
    (f : Hom target (fun _ : Fin 1 => value FreeGroup.of w)) :
    ∃ e : (surface w quadratic f).J ≃ Fin 1,
      (∀ j, (surface w quadratic f).port j = f.port (e j)) ∧
      (∀ j, (surface w quadratic f).degree j = f.degree (e j)) :=
  ⟨Equiv.refl _,fun _ => rfl,fun _ => rfl⟩

end OneBoundary
end WellNestedWordProblem.RelativeSurfaceMaps.Relative

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.Relative.Hom.restrictSource
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.Relative.OneBoundary.surface_carries
