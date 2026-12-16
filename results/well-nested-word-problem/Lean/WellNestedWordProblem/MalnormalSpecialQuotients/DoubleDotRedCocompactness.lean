import WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDotTransverseAction
import WellNestedWordProblem.MalnormalSpecialQuotients.FiniteIndexOrbits

/-! The red peripheral carriers are cocompact under their actual
stabilizers in the finite parity cover. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical CategoryTheory WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.MalnormalSpecialQuotients.ArtinHull WellNestedWordProblem.CubicalGeometry.Depth
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.MalnormalSpecialQuotients.Superconvex
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {G L V I : Type} [GroupLaw G] [Fintype L] [Finite V] [Fintype I]
variable {E : L → L → Prop} {X : Local E V} (o : V)
variable (e : G ≃* loops X o) (P : I → Subgroup G) (Z : I → Peripheral X) (p : PeripheralFrame X o Z)
variable [∀ i,Finite (Z i).W]

private abbrev Based := End (Foot (X := X) (o,0))

/-- The cocompact red carrier estimates pass from the ambient marked
finite special model to the deck group of the parity cover. -/
theorem red_carrier_near_stabilizer
    (loops_at : ∀ i,p.basedLoops i = (P i).map (inclusion X o e))
    (root : sites X o) (c : Coset P) :
    letI := developedDeckAction (X := X) o
    letI := redLabelAction o e P
    ∃ R : ℕ, peripheralSupport X o e P Z p c ⊆ orbitNear (D := metric X o) root
      (MulAction.stabilizer (Based (X := X) o) c) R := by
  let φ : Based (X := X) o →* G := e.symm.toMonoidHom.comp (ambientDeckHom o)
  let H := MulAction.stabilizer G c
  let _ : MulAction (loops X o) (sites X o) := Development.deck X o
  let _ : MulAction G (sites X o) := MulAction.compHom _ e.toMonoidHom
  have iso (g : G) (x y : sites X o) : (metric X o).d (g • x) (g • y) = (metric X o).d x y :=
    translate_dist (inclusion X o e g) x.val y.val
  have range : φ.range = (ambientDeckHom (X := X) o).range.map e.symm.toMonoidHom := by
    ext g
    constructor
    · rintro ⟨a,read⟩
      exact ⟨ambientDeckHom o a,⟨a,rfl⟩,read⟩
    · rintro ⟨z,⟨a,rfl⟩,read⟩
      exact ⟨a,read⟩
  let _ : φ.range.FiniteIndex := by
    rw [range,ambient_deck_range]
    exact Subgroup.FiniteIndex.map_of_surjective _ e.symm.surjective
  obtain ⟨B,closes⟩ := peripheral_support_near X o e P Z p loops_at
  let base := orbitPoint X o e c.coset.out
  let Y := peripheralSupport X o e P Z p c
  have near : Y ⊆ orbitNear (D := metric X o) root H (B + (metric X o).d base root) := by
    intro x inside
    obtain ⟨g,tags,dist_⟩ := closes c x inside
    let h := g*c.coset.out⁻¹
    have read : h*c.coset.out = g := inv_mul_cancel_right _ _
    have fix : h • c = c := by
      calc
        h • c = h • representative P c.label c.coset.out :=
          congrArg (h • ·) (own_rep P c).symm
        _ = representative P c.label (h*c.coset.out) := rfl
        _ = c := (congrArg (representative P c.label) read).trans tags
    have front : h • base = orbitPoint X o e g := by
      apply Subtype.ext
      change inclusion X o e h * inclusion X o e c.coset.out = inclusion X o e g
      rw [←map_mul,read]
    refine ⟨⟨h,fix⟩,?_⟩
    have tri := (metric X o).triangle x (h • base) (h • root)
    exact tri.trans (Nat.add_le_add (front.symm ▸ dist_) (iso h base root).le)
  obtain ⟨R,restricted⟩ := cocompact_comap φ root iso H Y _ near
  let _ : MulAction (Based (X := X) o) (sites X o) := developedDeckAction o
  let _ : MulAction (Based (X := X) o) (Coset P) := redLabelAction o e P
  refine ⟨R,?_⟩
  intro x hx
  obtain ⟨h,close⟩ := restricted hx
  have fix : h.val • c = c := h.property
  have same : φ h.val • root = h.val • root := by
    apply Subtype.ext
    change (e (e.symm (ambientDeckHom o h.val))).val * root.val = word h.val * root.val
    exact congrArg (fun z : loops X o => z.val*root.val) (e.apply_symm_apply (ambientDeckHom o h.val))
  exact ⟨⟨h.val,fix⟩,same ▸ close⟩

end
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube.red_carrier_near_stabilizer
