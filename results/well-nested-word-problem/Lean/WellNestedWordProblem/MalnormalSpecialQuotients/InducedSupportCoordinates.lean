import WellNestedWordProblem.MalnormalSpecialQuotients.InducedPeripheralElevations
import WellNestedWordProblem.MalnormalSpecialQuotients.PeripheralRepresentativeSupport
import WellNestedWordProblem.MalnormalSpecialQuotients.DevelopmentPullback

/-! The induced peripheral supports have exactly the old developed
coordinates. Their overlap and hyperbolicity constants are preserved. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.Cover WellNestedWordProblem.CubicalGeometry.Depth
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.MalnormalSpecialQuotients.Superconvex WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts
open MullerSchupp.GroupComparisons (GroupLaw)
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {L V I G Q R S : Type} {E : L → L → Prop}
variable [Group Q] [Group R] [Group S] [GroupLaw G]
variable (π : Artin E →* Q) (ρ : Artin E →* R) (τ : Artin E →* S)
variable {X : Local E V} {o : V}

private abbrev Y (X : Local E V) := tripleCover π ρ τ X
private abbrev b (o : V) : ((V × Q) × R) × S := tripleFoot o

/-- Project a developed coordinate to the original model. This
does not change the Artin coordinate. -/
def coverSitesDown : sites (Y π ρ τ X) (b (Q := Q) (R := R) (S := S) o) ≃ sites X o where
  toFun x := ⟨x.val,triple_sites π ρ τ X (b (Q := Q) (R := R) (S := S) o) ▸ x.property⟩
  invFun x := ⟨x.val,(triple_sites π ρ τ X (b (Q := Q) (R := R) (S := S) o)).symm ▸ x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem cover_sites_isometric (x y : sites (Y π ρ τ X) (b (Q := Q) (R := R) (S := S) o)) :
    (metric (Y π ρ τ X) (b o)).d x y =
      (metric X o).d (coverSitesDown π ρ τ x) (coverSitesDown π ρ τ y) := rfl

theorem cover_four_point (C : ℕ) (hyp : Rips.FourPoint (metric X o) C) :
    Rips.FourPoint (metric (Y π ρ τ X) (b o)) C :=
  four_point_pullback (coverSitesDown π ρ τ) (cover_sites_isometric π ρ τ) hyp

variable (e : G ≃* loops X o) (P : I → Subgroup G) {Z : I → Peripheral X}
variable (p : PeripheralFrame X o Z)

private abbrev B := tripleCoverSubgroup π ρ τ X o e
private abbrev family := inducedPeripheral (B π ρ τ e) P

/-- The original support is the pullback of the corresponding
induced support under unchanged developed coordinates. -/
theorem induced_support_preserved
    (loops_at : ∀ i, p.basedLoops i = (P i).map (inclusion X o e))
    (c : Coset (family π ρ τ e P)) :
    peripheralSupport (Y π ρ τ X) (b o) (tripleCoverEquiv π ρ τ X o e) (family π ρ τ e P)
      (inducedElevation π ρ τ e P p) (elevationFrame π ρ τ e P p) c =
      (coverSitesDown π ρ τ) ⁻¹' peripheralSupport X o e P Z p (originalCoset (B π ρ τ e) P c) := by
  let H := B π ρ τ e
  let f := elevationFrame π ρ τ e P p
  let F := inducedElevation π ρ τ e P p
  let e' := tripleCoverEquiv π ρ τ X o e
  let φ := inclusion X o e
  let down := coverSitesDown (X := X) (o := o) π ρ τ
  rcases c with ⟨⟨i,j⟩,q⟩
  let s : Label H P := ⟨i,j⟩
  let c : Coset (inducedPeripheral H P) := ⟨s,q⟩
  let r := originalCoset H P c
  let g := q.out.val*j.out.out⁻¹
  have index : r.label = i := rfl
  have represented : representative P r.label g = r := by
    change representative P i (q.out.val*j.out.out⁻¹) = originalCoset H P c
    rw [←own_rep (inducedPeripheral H P) c,original_coset_representative]
  have old := peripheral_coordinates_of_representative e P p loops_at r g represented
  have writing (u : Artin E) :
      peripheralStart (Y π ρ τ X) (b o) e' f c * u = (φ g * p.offset i) * u := by
    change φ q.out.val * ((φ j.out.out)⁻¹ * p.offset i) * u = φ (q.out.val*j.out.out⁻¹) * p.offset i * u
    simp only [map_mul,map_inv,mul_assoc]
  have same_sites : sites (F s).Y (f s) = sites (Z i).Y (p i) :=
    induced_elevation_sites π ρ τ e P p s
  ext x
  change x ∈ peripheralSupport (Y π ρ τ X) (b o) e' (inducedPeripheral H P) F f c ↔
    down x ∈ peripheralSupport X o e P Z p r
  constructor
  · rintro ⟨u,read⟩
    have coord : (down x).val ∈ Subtype.val '' peripheralSupport X o e P Z p r := by
      rw [old]
      have hit : u.val ∈ sites (Z i).Y (p i) := same_sites ▸ u.property
      exact ⟨u.val,hit,(writing u.val).symm.trans read⟩
    obtain ⟨v,hv,read'⟩ := coord
    exact (Subtype.ext read' : v = down x) ▸ hv
  · intro hit
    have coord : (down x).val ∈ Subtype.val '' peripheralSupport X o e P Z p r :=
      ⟨down x,hit,rfl⟩
    rw [old] at coord
    obtain ⟨u,h,read⟩ := coord
    refine ⟨⟨u,same_sites.symm ▸ (show u ∈ sites (Z i).Y (p i) from h)⟩,?_⟩
    exact (writing u).trans read

theorem induced_support_overlap
    (loops_at : ∀ i, p.basedLoops i = (P i).map (inclusion X o e))
    (C M : ℕ) (overlap : ∀ u v : Coset P, u ≠ v →
      OverlapBound (metric X o) (peripheralSupport X o e P Z p u) (peripheralSupport X o e P Z p v) C M)
    (u v : Coset (family π ρ τ e P)) (different : u ≠ v) :
    let F := inducedElevation π ρ τ e P p
    let f := elevationFrame π ρ τ e P p
    let e' := tripleCoverEquiv π ρ τ X o e
    OverlapBound (metric (Y π ρ τ X) (b o))
      (peripheralSupport _ _ e' (family π ρ τ e P) F f u)
      (peripheralSupport _ _ e' (family π ρ τ e P) F f v) C M := by
  dsimp only
  rw [induced_support_preserved π ρ τ e P p loops_at,induced_support_preserved π ρ τ e P p loops_at]
  let old := originalCoset (B π ρ τ e) P
  have distinct : old u ≠ old v := fun eq => different ((original_coset_bijective (B π ρ τ e) P).injective eq)
  exact overlap_pullback (coverSitesDown π ρ τ) (cover_sites_isometric π ρ τ) (overlap _ _ distinct)

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.induced_support_preserved
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.induced_support_overlap
