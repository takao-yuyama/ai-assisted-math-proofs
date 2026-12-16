import WellNestedWordProblem.MalnormalSpecialQuotients.FiniteOrbitCoreObservations
import Mathlib.Algebra.Group.Subgroup.Pointwise

/-! The trace of a coset observation at a selected incidence is
its stabilizer along that incidence. Two selected incidences
can have the same read only if the enlarged subgroup carries
one chosen collar to the other. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling

noncomputable section

variable {G E I V : Type} [Group G] [Group E] [MulAction G V]
variable (f : E →* G) (A : V) (a : I → G) (U : Subgroup G)
variable (fixed : ∀ h : E, f h • A = A)

def coreCollarIncidence (i : I) : E →* G :=
  (MulAut.conj (a i)⁻¹).toMonoidHom.comp f

def coreCollarCosetRead (i : I) (h : E) : G ⧸ U :=
  QuotientGroup.mk (f h * a i)

theorem core_collar_read_moves (i : I) (g h : E) :
    coreCollarCosetRead f a U i (g * h) = f g • coreCollarCosetRead f a U i h := by
  change (QuotientGroup.mk (f (g*h)*a i) : G ⧸ U) = QuotientGroup.mk (f g * (f h * a i))
  rw [map_mul, mul_assoc]

private theorem coset_read_difference (i : I) (g h : E) :
    (f g * a i)⁻¹ * (f h * a i) = coreCollarIncidence f a i (g⁻¹*h) := by
  change (f g * a i)⁻¹ * (f h * a i) = (a i)⁻¹ * f (g⁻¹*h) * ((a i)⁻¹)⁻¹
  rw [map_mul, map_inv, inv_inv]
  group

theorem core_collar_read_eq_same_incidence (i : I) (g h : E) :
    coreCollarCosetRead f a U i g = coreCollarCosetRead f a U i h ↔
      g⁻¹*h ∈ U.comap (coreCollarIncidence f a i) := by
  change (QuotientGroup.mk (f g*a i) : G⧸U) = QuotientGroup.mk (f h*a i) ↔ _
  rw [QuotientGroup.eq]
  exact iff_of_eq (congrArg (fun k => k ∈ U) (coset_read_difference f a i g h))

include fixed in
theorem core_collar_read_distinguishes_selected_incidences
    (rigid : ∀ i j (k : G), k ∈ U → k • ((a i)⁻¹ • A) = (a j)⁻¹ • A → i = j)
    {i j : I} {g h : E} (eq : coreCollarCosetRead f a U i g = coreCollarCosetRead f a U j h) :
    i = j := by
  let k := (f h * a j)⁻¹ * (f g * a i)
  have inU : k ∈ U := QuotientGroup.eq.mp eq.symm
  apply rigid i j k inU
  rw [←mul_smul]
  change (((f h * a j)⁻¹ * (f g * a i)) * (a i)⁻¹) • A = (a j)⁻¹ • A
  have read : ((f h * a j)⁻¹ * (f g * a i)) * (a i)⁻¹ = (a j)⁻¹ * f (h⁻¹*g) := by
    rw [map_mul, map_inv]
    group
  rw [read, mul_smul, fixed]

include fixed in
theorem same_core_collar_traces_give_same_read_equality
    {G' V' : Type} [Group G'] [MulAction G' V']
    (f' : E →* G') (a' : I → G') (B : V') (U' : Subgroup G')
    (fixed' : ∀ h : E, f' h • B = B)
    (rigid : ∀ i j (k : G), k ∈ U → k • ((a i)⁻¹ • A) = (a j)⁻¹ • A → i = j)
    (rigid' : ∀ i j (k : G'), k ∈ U' → k • ((a' i)⁻¹ • B) = (a' j)⁻¹ • B → i = j)
    (trace : ∀ i, U.comap (coreCollarIncidence f a i) = U'.comap (coreCollarIncidence f' a' i))
    (i j : I) (g h : E) :
    coreCollarCosetRead f a U i g = coreCollarCosetRead f a U j h ↔
      coreCollarCosetRead f' a' U' i g = coreCollarCosetRead f' a' U' j h := by
  constructor
  · intro eq
    obtain rfl := core_collar_read_distinguishes_selected_incidences f A a U fixed rigid eq
    rw [core_collar_read_eq_same_incidence, ←trace]
    exact (core_collar_read_eq_same_incidence f a U _ _ _).mp eq
  · intro eq
    obtain rfl := core_collar_read_distinguishes_selected_incidences f' B a' U' fixed' rigid' eq
    rw [core_collar_read_eq_same_incidence, trace]
    exact (core_collar_read_eq_same_incidence f' a' U' _ _ _).mp eq

end
end WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.TreeFilling.same_core_collar_traces_give_same_read_equality
