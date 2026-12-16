import WNBassStabilizerGeneration
import Mathlib.Algebra.Group.Action.Sigma
import Mathlib.GroupTheory.GroupAction.Quotient

/-! A peripheral circle contributes one orbit of flags with stabilizer
its marked cyclic subgroup. Different circles retain different labels,
even if their cyclic subgroups or attachment sites coincide. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.PeripheralFlags

open MullerSchupp.GroupTree WNPlane.FreeFactors WellNestedWordProblem.BassSerre
attribute [local instance] WNPlane.projectInstance

variable {G V I : Type} [Group G] {t : Rooted V}
variable (mark : I → G)

abbrev Flag := Σ i : I, G ⧸ Subgroup.zpowers (mark i)

instance flagAction : MulAction G (Flag mark) where
  smul g p := ⟨p.1,g • p.2⟩
  one_smul := by
    rintro ⟨i,p⟩
    exact congrArg (Sigma.mk (β := fun j => G ⧸ Subgroup.zpowers (mark j)) i) (one_smul G p)
  mul_smul := by
    rintro g h ⟨i,p⟩
    exact congrArg (Sigma.mk (β := fun j => G ⧸ Subgroup.zpowers (mark j)) i) (mul_smul g h p)

def ofGroup (i : I) (g : G) : Flag mark := ⟨i,(g : G ⧸ Subgroup.zpowers (mark i))⟩

def base (i : I) : Flag mark := ofGroup mark i 1

@[simp] theorem move_ofGroup (i : I) (g h : G) :
    g • ofGroup mark i h = ofGroup mark i (g * h) := rfl

theorem from_base (p : Flag mark) : ∃ g : G, g • base mark p.1 = p := by
  rcases p with ⟨i,q⟩
  induction q using Quotient.inductionOn with
  | _ g => exact ⟨g,by rw [base,move_ofGroup,mul_one]; rfl⟩

/-- Flag orbits are canonically named by the original peripheral labels. -/
theorem orbit_names :
    Function.Bijective (fun i => (⟦base mark i⟧ : MulAction.orbitRel.Quotient G (Flag mark))) := by
  constructor
  · intro i j h
    obtain ⟨g,hg⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp (Quotient.exact h))
    exact (congrArg Sigma.fst hg).symm
  · refine Quotient.ind ?_
    intro p
    obtain ⟨g,eq⟩ := from_base mark p
    refine ⟨p.1,Eq.symm (Quotient.sound ?_)⟩
    exact MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr ⟨g,eq⟩)

theorem base_stabilizer (i : I) : MulAction.stabilizer G (base mark i) = Subgroup.zpowers (mark i) := by
  ext g
  change g • ofGroup mark i 1 = ofGroup mark i 1 ↔ _
  rw [move_ofGroup,mul_one,eq_comm]
  constructor
  · intro h
    have hit := sigma_mk_injective (β := fun j => G ⧸ Subgroup.zpowers (mark j)) h
    simpa only [inv_one,one_mul] using QuotientGroup.eq.mp hit
  · intro h
    have read : ((1 : G) : G ⧸ Subgroup.zpowers (mark i)) = (g : G ⧸ Subgroup.zpowers (mark i)) :=
      QuotientGroup.eq.mpr (by simpa only [inv_one,one_mul] using h)
    exact congrArg (Sigma.mk (β := fun j => G ⧸ Subgroup.zpowers (mark j)) i) read

variable (a : Action G V t) (center : I → V)
variable (fixed : ∀ i, a.act (mark i) (center i) = center i)

/-- Extend chosen fixed vertices equivariantly over the peripheral cosets. -/
def site (p : Flag mark) : V :=
  Quotient.liftOn p.2 (fun g => a.act g (center p.1)) (by
    intro g h eq
    have powers : Subgroup.zpowers (mark p.1) ≤ Fix a (center p.1) :=
      Subgroup.zpowers_le.mpr (fixed p.1)
    have keep : a.act (g⁻¹ * h) (center p.1) = center p.1 :=
      powers ((QuotientGroup.leftRel_apply).mp eq)
    have coincide := congrArg (a.act g) keep
    rw [← act_mul,mul_inv_cancel_left] at coincide
    exact coincide.symm)

@[simp] theorem site_ofGroup (i : I) (g : G) :
    site mark a center fixed (ofGroup mark i g) = a.act g (center i) := rfl

theorem site_move (g : G) (p : Flag mark) :
    site mark a center fixed (g • p) = a.act g (site mark a center fixed p) := by
  rcases p with ⟨i,q⟩
  induction q using Quotient.inductionOn with
  | _ h => exact a.mul g h (center i)

theorem site_base (i : I) : site mark a center fixed (base mark i) = center i := a.unit _

end WellNestedWordProblem.RelativeSurfaceMaps.PeripheralFlags

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralFlags.orbit_names
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralFlags.base_stabilizer
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.PeripheralFlags.site_move
