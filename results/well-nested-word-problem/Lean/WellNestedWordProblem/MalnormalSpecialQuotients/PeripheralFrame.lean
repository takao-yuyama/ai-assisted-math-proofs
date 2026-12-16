import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinOrbitMetric
import WellNestedWordProblem.CubicalGeometry.TaggedCosets
import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinTranslatedDevelopments

/-! A peripheral development is based using a specified route
from the ambient basepoint to the foot of that peripheral model. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Peripheral

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical

variable {L V : Type} {E : L → L → Prop} {X : Local E V} (P : Peripheral X)

/-- The cubical peripheral map preserves the displacement of any
signed path. -/
theorem map_path {x y : P.W} {g : Artin E} (p : Path P.Y x g y) :
    Path X (P.vertex x) g (P.vertex y) := by
  induction p with
  | nil => exact .nil _
  | plus a _ e ih => exact .plus a ih (P.map_edge a e)
  | minus a _ e ih => exact .minus a ih (P.map_edge a e)

end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Peripheral

namespace WellNestedWordProblem.MalnormalSpecialQuotients.Development

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot WellNestedWordProblem.CubicalGeometry.Depth
open WellNestedWordProblem.MalnormalSpecialQuotients.Superconvex WellNestedWordProblem.Geometry.TriangleCore
attribute [local instance] WellNestedWordProblem.Geometry.Electric.Combing.toGroup
noncomputable section

variable {L V I G : Type} {E : L → L → Prop} {X : Local E V} {o : V}

/-- Paths for basing all peripheral models in the same ambient
loop group, including models at distinct vertices in a cover. -/
structure PeripheralFrame (X : Local E V) (o : V) (Z : I → Peripheral X) where
  point : ∀ i, (Z i).W
  offset : I → Artin E
  route : ∀ i, Path X o (offset i) ((Z i).vertex (point i))

namespace PeripheralFrame

variable {Z : I → Peripheral X}

instance instCoeFunForallW : CoeFun (PeripheralFrame X o Z) (fun _ => ∀ i, (Z i).W) := ⟨point⟩

/-- The specialization in which all feet are already at the ambient
basepoint. -/
def atBase (p : ∀ i, (Z i).W) (h : ∀ i, (Z i).vertex (p i) = o) : PeripheralFrame X o Z where
  point := p
  offset := fun _ => 1
  route i := (h i).symm ▸ Path.nil o

def basedLoops (f : PeripheralFrame X o Z) (i : I) : Subgroup (Artin E) :=
  (loops (Z i).Y (f i)).map (MulAut.conj (f.offset i)).toMonoidHom

theorem loop_of_based (f : PeripheralFrame X o Z) (i : I) {g : Artin E}
    (inc : g ∈ f.basedLoops i) :
    (f.offset i)⁻¹ * g * f.offset i ∈ loops (Z i).Y (f i) := by
  obtain ⟨h,hm,read⟩ := inc
  change f.offset i*h*(f.offset i)⁻¹ = g at read
  have eq : (f.offset i)⁻¹ * g * f.offset i = h := by
    rw [←read]
    group
  exact eq.symm ▸ hm

theorem based_of_loop (f : PeripheralFrame X o Z) (i : I) {g : Artin E}
    (inc : g ∈ loops (Z i).Y (f i)) :
    f.offset i * g * (f.offset i)⁻¹ ∈ f.basedLoops i := ⟨g,inc,rfl⟩

@[simp] theorem at_base_loops (p : ∀ i, (Z i).W) (h : ∀ i, (Z i).vertex (p i) = o) (i : I) :
    (atBase p h : PeripheralFrame X o Z).basedLoops i = loops (Z i).Y (p i) := by
  change (loops (Z i).Y (p i)).map (MulAut.conj (1 : Artin E)).toMonoidHom = _
  rw [map_one]
  exact Subgroup.map_id _

/-- The support of a peripheral development in the ambient
development, after basing along its specified route. -/
def support (f : PeripheralFrame X o Z) (i : I) : Set (sites X o) :=
  {x | ∃ y : sites (Z i).Y (f i), f.offset i * y.val = x.val}

end PeripheralFrame

variable [Group G] (X : Local E V) (o : V) (e : G ≃* loops X o) {P : I → Subgroup G}
variable {Z : I → Peripheral X} (f : PeripheralFrame X o Z)

/-- The initial coordinate of the peripheral coset representative. -/
def peripheralStart (c : Coset P) : Artin E :=
  inclusion X o e c.coset.out * f.offset c.label

/-- The developed support of a peripheral coset. -/
def peripheralSupport (P : I → Subgroup G) (Z : I → Peripheral X)
    (f : PeripheralFrame X o Z) (c : Coset P) : Set (sites X o) :=
  {x | ∃ y : sites (Z c.label).Y (f c.label), peripheralStart X o e f c * y.val = x.val}

theorem peripheral_start_route (c : Coset P) :
    Path X o (peripheralStart X o e f c) ((Z c.label).vertex (f c.label)) :=
  (e c.coset.out).property.append (f.route c.label)

theorem left_translate_peripheral_start
    (groups : ∀ i, f.basedLoops i = (P i).map (inclusion X o e))
    (g : G) (c : Coset P) : ∃ k : loops (Z c.label).Y (f c.label),
    peripheralStart X o e f (g • c) * k.val = inclusion X o e g * peripheralStart X o e f c := by
  obtain ⟨i,q⟩ := c
  let d : G ⧸ P i := g • q
  have at_d : (QuotientGroup.mk d.out : G ⧸ P i) = QuotientGroup.mk (g*q.out) := by
    calc
      (QuotientGroup.mk d.out : G ⧸ P i) = d := QuotientGroup.out_eq' d
      _ = g • (QuotientGroup.mk q.out : G ⧸ P i) := congrArg (g • ·) (QuotientGroup.out_eq' q).symm
      _ = _ := rfl
  let h := d.out⁻¹*(g*q.out)
  have inside : h ∈ P i := QuotientGroup.eq.mp at_d
  have based : inclusion X o e h ∈ f.basedLoops i :=
    (groups i).symm ▸ Subgroup.mem_map_of_mem _ inside
  refine ⟨⟨_,f.loop_of_based i based⟩,?_⟩
  let u := f.offset i
  let σ := inclusion X o e
  change σ d.out * u * (u⁻¹ * σ h * u) = σ g * (σ q.out * u)
  have read : d.out*h=g*q.out := mul_inv_cancel_left _ _
  have calc_h : σ d.out * σ h = σ g * σ q.out := by
    rw [←map_mul,read,map_mul]
  calc
    σ d.out * u * (u⁻¹ * σ h * u) = σ d.out * σ h * u := by group
    _ = _ := by rw [calc_h,mul_assoc]

end
end WellNestedWordProblem.MalnormalSpecialQuotients.Development

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.Development.left_translate_peripheral_start
