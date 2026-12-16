import WellNestedWordProblem.MalnormalSpecialQuotients.InducedSupportCoordinates

/-! Superconvexity and pathwise embeddedness survive passage to the
actual connected peripheral models used in the hierarchy. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.Cover WellNestedWordProblem.CubicalGeometry.Depth
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.MalnormalSpecialQuotients.Superconvex
open MullerSchupp.GroupComparisons (GroupLaw)
attribute [local instance] Electric.Combing.toGroup
noncomputable section

variable {L V I G Q R S : Type} {E : L → L → Prop}
variable [Group Q] [Group R] [Group S] [GroupLaw G]
variable (π : Artin E →* Q) (ρ : Artin E →* R) (τ : Artin E →* S)
variable {X : Local E V} {o : V} (e : G ≃* loops X o)
variable (P : I → Subgroup G) {Z : I → Peripheral X} (p : PeripheralFrame X o Z)

private abbrev B := tripleCoverSubgroup π ρ τ X o e
private abbrev Y (X : Local E V) := tripleCover π ρ τ X
private abbrev b (o : V) : ((V × Q) × R) × S := tripleFoot o

theorem induced_frame_support
    (j : Label (B π ρ τ e) P) :
    (elevationFrame π ρ τ e P p).support j =
      (coverSitesDown π ρ τ) ⁻¹'
        {v : sites X o | v.val ∈ (((inclusion X o e j.2.out.out)⁻¹) * ·) '' (Subtype.val '' p.support j.1)} := by
  let k := (inclusion X o e j.2.out.out)⁻¹
  let i := j.1
  let F := inducedElevation π ρ τ e P p
  let f := elevationFrame π ρ τ e P p
  let down := coverSitesDown (X := X) (o := o) π ρ τ
  have same_sites := induced_elevation_sites π ρ τ e P p j
  ext x
  change (∃ y : sites (F j).Y (f j), k*p.offset i*y.val = x.val) ↔
    (down x).val ∈ (k * ·) '' (Subtype.val '' p.support i)
  constructor
  · rintro ⟨y,read⟩
    let w : sites (Z i).Y (p i) := ⟨y.val,same_sites ▸ y.property⟩
    obtain ⟨v,path⟩ := w.property
    let z : sites X o := ⟨_,_,(p.route i).append ((Z i).map_path path)⟩
    exact ⟨z.val,⟨z,⟨w,rfl⟩,rfl⟩,by
      change k*(p.offset i*y.val) = x.val
      rw [←mul_assoc,read]⟩
  · rintro ⟨_,⟨z,⟨w,read⟩,rfl⟩,eq⟩
    refine ⟨⟨w.val,same_sites.symm ▸ w.property⟩,?_⟩
    change k*z.val = x.val at eq
    rw [mul_assoc,read,eq]

theorem induced_elevation_superconvex
    (super_ : ∀ i, ContainsLines (metric X o) (p.support i))
    (j : Label (B π ρ τ e) P) :
    ContainsLines (metric (Y π ρ τ X) (b o)) ((elevationFrame π ρ τ e P p).support j) := by
  rw [induced_frame_support π ρ τ e P p]
  apply contains_lines_pullback (coverSitesDown π ρ τ) (cover_sites_isometric π ρ τ)
  apply contains_lines_translated (e j.2.out.out).property.reverse
  have eq : {v : sites X o | v.val ∈ Subtype.val '' p.support j.1} = p.support j.1 := by
    ext v
    exact ⟨fun ⟨w,h,read⟩ => (Subtype.ext read : w = v) ▸ h,fun h => ⟨v,h,rfl⟩⟩
  rw [eq]
  exact super_ j.1

private theorem parity_component_forget {X₀ : Local E V} (T : Peripheral X₀) (w : T.W)
    {x y : (peripheralComponent T w).W × Mask X₀} {g : Artin E}
    (p : Path (DoubleDot.Peripheral.elevation (peripheralComponent T w)) x g y) :
    Path (DoubleDot.Peripheral.elevation T) (x.1.val,x.2) g (y.1.val,y.2) := by
  induction p with
  | nil => exact .nil _
  | plus a _ h ih => exact ih.plus a h
  | minus a _ h ih => exact ih.minus a h

/-- An embedded full pullback has embedded connected elevations
when each elevation is taken as a separate peripheral model. -/
theorem induced_parity_embedded
    (embed : ∀ (i : I) (x y : (triplePeripheral π ρ τ (Z i)).W × Mask (Y π ρ τ X)) (g : Artin E),
      Path (DoubleDot.Peripheral.elevation (triplePeripheral π ρ τ (Z i))) x g y →
      DoubleDot.Peripheral.image (triplePeripheral π ρ τ (Z i)) x =
        DoubleDot.Peripheral.image (triplePeripheral π ρ τ (Z i)) y → x = y)
    (j : Label (B π ρ τ e) P) (x y : (inducedElevation π ρ τ e P p j).W × Mask (Y π ρ τ X))
    (g : Artin E) (walk : Path (DoubleDot.Peripheral.elevation (inducedElevation π ρ τ e P p j)) x g y)
    (same : DoubleDot.Peripheral.image (inducedElevation π ρ τ e P p j) x =
      DoubleDot.Peripheral.image (inducedElevation π ρ τ e P p j) y) :
    x = y := by
  let T := triplePeripheral π ρ τ (Z j.1)
  have old : (x.1.val,x.2) = (y.1.val,y.2) := embed j.1 _ _ g
    (parity_component_forget T (elevationPoint π ρ τ e P p j) walk) same
  have last : x.2 = y.2 := congrArg (fun z : T.W × Mask (Y π ρ τ X) => z.2) old
  exact Prod.ext (Subtype.ext (congrArg Prod.fst old)) last

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.induced_elevation_superconvex
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.induced_parity_embedded
