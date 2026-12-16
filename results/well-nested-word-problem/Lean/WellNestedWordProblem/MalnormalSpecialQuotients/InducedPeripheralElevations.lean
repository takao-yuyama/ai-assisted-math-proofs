import WellNestedWordProblem.MalnormalSpecialQuotients.TripleNormalCover
import WellNestedWordProblem.MalnormalSpecialQuotients.PeripheralComponents
import WellNestedWordProblem.MalnormalSpecialQuotients.PeripheralFrame
import WellNestedWordProblem.MalnormalSpecialQuotients.CoverCosetBijection

/-! Each induced peripheral subgroup is represented by one connected
elevation, placed at the sheet of its double-coset representative. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.Cover
open MullerSchupp.GroupComparisons (GroupLaw)
attribute [local instance] WellNestedWordProblem.Geometry.Electric.Combing.toGroup
noncomputable section

variable {L V I G Q R S : Type} {E : L → L → Prop}
variable [Group Q] [Group R] [Group S] [GroupLaw G]
variable (π : Artin E →* Q) (ρ : Artin E →* R) (τ : Artin E →* S)
variable {X : Local E V} {o : V} (e : G ≃* loops X o)
variable (P : I → Subgroup G) {Z : I → Peripheral X} (p : PeripheralFrame X o Z)

private abbrev B := tripleCoverSubgroup π ρ τ X o e
private abbrev Y := tripleCover π ρ τ X
private abbrev b : ((V × Q) × R) × S := tripleFoot o

def elevationOffset (j : Label (B π ρ τ e) P) : Artin E :=
  (inclusion X o e j.2.out.out)⁻¹ * p.offset j.1

def elevationPoint (j : Label (B π ρ τ e) P) : (triplePeripheral π ρ τ (Z j.1)).W :=
  tripleSheet π ρ τ (elevationOffset π ρ τ e P p j) (p j.1)

def inducedElevation (j : Label (B π ρ τ e) P) : Peripheral (Y (X := X) π ρ τ) :=
  peripheralComponent (triplePeripheral π ρ τ (Z j.1)) (elevationPoint π ρ τ e P p j)

/-- The basepoint route of each induced model is the old route
preceded by the inverse of its chosen double-coset representative. -/
def elevationFrame :
    PeripheralFrame (Y (X := X) π ρ τ) (b (Q := Q) (R := R) (S := S) (o := o))
      (inducedElevation π ρ τ e P p) where
  point j := componentFoot _ (elevationPoint π ρ τ e P p j)
  offset := elevationOffset π ρ τ e P p
  route j :=
    let g := (e j.2.out.out).property.reverse.append (p.route j.1)
    triple_path_from_foot π ρ τ g

theorem induced_elevation_connected (j : Label (B π ρ τ e) P) (v : (inducedElevation π ρ τ e P p j).W) :
    ∃ g, Path (inducedElevation π ρ τ e P p j).Y (elevationFrame π ρ τ e P p j) g v :=
  component_connected _ _ v

theorem induced_elevation_finite [Finite Q] [Finite R] [Finite S] [∀ i, Finite (Z i).W]
    (j : Label (B π ρ τ e) P) :
    Finite (inducedElevation π ρ τ e P p j).W := by
  let W := (((Z j.1).W × Q) × R) × S
  let _ : Finite W := inferInstanceAs (Finite ((((Z j.1).W × Q) × R) × S))
  let projection : (inducedElevation π ρ τ e P p j).W → W := Subtype.val
  exact Finite.of_injective projection Subtype.val_injective

theorem induced_elevation_sites (j : Label (B π ρ τ e) P) :
    sites (inducedElevation π ρ τ e P p j).Y (elevationFrame π ρ τ e P p j) = sites (Z j.1).Y (p j.1) := by
  let W := (triplePeripheral π ρ τ (Z j.1)).Y
  let v := elevationPoint π ρ τ e P p j
  exact (component_sites (X := W) v).trans (triple_sites π ρ τ (Z j.1).Y v)

theorem induced_elevation_raw_loops (j : Label (B π ρ τ e) P) :
    loops (inducedElevation π ρ τ e P p j).Y (elevationFrame π ρ τ e P p j) =
      loops (Z j.1).Y (p j.1) ⊓ tripleKernel π ρ τ := by
  let W := (triplePeripheral π ρ τ (Z j.1)).Y
  let v := elevationPoint π ρ τ e P p j
  exact (component_loops W v).trans (triple_loops π ρ τ (Z j.1).Y v)

private theorem triple_kernel_conjugate (u g : Artin E) :
    u*g*u⁻¹ ∈ tripleKernel π ρ τ ↔ g ∈ tripleKernel π ρ τ := by
  let K := tripleKernel π ρ τ
  have normal : K.Normal := inferInstance
  exact ⟨fun h => by
    have hit := normal.conj_mem _ h u⁻¹
    rw [inv_inv] at hit
    convert hit using 1; group,fun h => normal.conj_mem _ h u⟩

theorem induced_elevation_based_loops
    (based : ∀ i, p.basedLoops i = (P i).map (inclusion X o e))
    (j : Label (B π ρ τ e) P) :
    (elevationFrame π ρ τ e P p).basedLoops j =
      (inducedPeripheral (B π ρ τ e) P j).map
        (inclusion (Y (X := X) π ρ τ) (b (o := o)) (tripleCoverEquiv π ρ τ X o e)) := by
  let H := B π ρ τ e
  let φ := inclusion X o e
  let q := j.2.out.out
  let u := p.offset j.1
  let v := elevationOffset π ρ τ e P p j
  have shift : v = (φ q)⁻¹*u := rfl
  let f := elevationFrame π ρ τ e P p
  let K := tripleKernel π ρ τ
  ext g
  constructor
  · rintro ⟨h,old,read⟩
    change v*h*v⁻¹=g at read
    have raw : h ∈ loops (Z j.1).Y (p j.1) ⊓ K :=
      induced_elevation_raw_loops π ρ τ e P p j ▸ old
    have moved : u*h*u⁻¹ ∈ (P j.1).map φ := based j.1 ▸ p.based_of_loop j.1 raw.1
    obtain ⟨k,hk,written⟩ := moved
    let l := q⁻¹*k*q
    have coord : φ l = g := by
      change φ (q⁻¹*k*q) = g
      rw [map_mul,map_mul,map_inv,written,←read,shift]
      group
    have mem : l ∈ H := by
      change φ l ∈ K
      rw [coord,←read]
      exact (triple_kernel_conjugate π ρ τ v h).mpr raw.2
    let l' : H := ⟨l,mem⟩
    refine ⟨l',?_,coord⟩
    apply (mem_peripheral H P j.1 j.2.out l').mpr
    have same : q*(q⁻¹*k*q)*q⁻¹ = k := by group
    exact same.symm ▸ hk
  · rintro ⟨k,hk,read⟩
    change φ k.val = g at read
    have old := (mem_peripheral H P j.1 j.2.out k).mp hk
    have mapped : φ (q*k.val*q⁻¹) ∈ p.basedLoops j.1 :=
      (based j.1).symm ▸ Subgroup.mem_map_of_mem φ old
    let h := u⁻¹*φ (q*k.val*q⁻¹)*u
    have raw : h ∈ loops (Z j.1).Y (p j.1) := p.loop_of_based j.1 mapped
    have coord : v*h*v⁻¹ = g := by
      rw [←read,shift]
      dsimp only [h]
      rw [map_mul,map_mul,map_inv]
      group
    have mem : h ∈ K := (triple_kernel_conjugate π ρ τ v h).mp (coord.symm ▸ (read ▸ k.property : g ∈ K))
    have in_model : h ∈ loops (inducedElevation π ρ τ e P p j).Y (f j) :=
      (induced_elevation_raw_loops π ρ τ e P p j).symm ▸ (show h ∈ _ ⊓ K from ⟨raw,mem⟩)
    exact ⟨h,in_model,coord⟩

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.induced_elevation_based_loops
