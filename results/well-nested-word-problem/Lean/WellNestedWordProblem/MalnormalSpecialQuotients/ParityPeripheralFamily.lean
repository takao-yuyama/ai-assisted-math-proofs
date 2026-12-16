import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinMarkedQuasiconvexReturn
import WellNestedWordProblem.MalnormalSpecialQuotients.CosetAlmostMalnormal

/-! The deck group of the parity cover is a finite-index normal
subgroup. Its peripheral groups are the stabilizers of finitely many
orbits of the original tagged cosets. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.Cover

variable {G I : Type} [Group G] [Finite I] (B : Subgroup G) [B.FiniteIndex]
variable (P : I → Subgroup G)

theorem induced_label_finite : Finite (Label B P) := by
  let _ (i : I) : Finite (Classes B P i) :=
    Finite.of_surjective (Quotient.mk _ : G ⧸ B → Classes B P i) Quotient.mk_surjective
  exact inferInstanceAs (Finite ((i : I) × Classes B P i))

end WellNestedWordProblem.MalnormalSpecialQuotients.Cover

namespace WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube

open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical CategoryTheory WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.MalnormalSpecialQuotients.Cover WellNestedWordProblem.CubicalGeometry.Depth
open MullerSchupp.GroupComparisons (GroupLaw)
attribute [local instance] WellNestedWordProblem.Geometry.Electric.Combing.toGroup
noncomputable section

variable {G L V I : Type} [GroupLaw G] [Fintype L] [Finite V]
variable {E : L → L → Prop} {X : Local E V} (o : V)
variable (e : G ≃* loops X o) (P : I → Subgroup G)

private abbrev Deck := End (Foot (X := X) (o,0))

abbrev paritySubgroup : Subgroup G := ((DoubleDot.parity X o).comp e.toMonoidHom).ker

instance parity_subgroup_finite_index : (paritySubgroup o e).FiniteIndex := inferInstance

theorem original_deck_range : (originalDeckHom X o e).range = paritySubgroup o e := by
  ext g
  constructor
  · rintro ⟨k,eq⟩
    have read : e g = ambientDeckHom o k := by
      rw [←eq]
      exact e.apply_symm_apply _
    have inner : ambientDeckHom o k ∈ (DoubleDot.parity X o).ker :=
      ambient_deck_range (X := X) o ▸ (show ambientDeckHom o k ∈ (ambientDeckHom o).range from ⟨k,rfl⟩)
    change e g ∈ (DoubleDot.parity X o).ker
    rw [read]
    exact inner
  · intro hg
    have inner : e g ∈ (DoubleDot.parity X o).ker := hg
    have attained : e g ∈ (ambientDeckHom (X := X) o).range :=
      (ambient_deck_range (X := X) o).symm ▸ inner
    obtain ⟨h,read⟩ := attained
    exact ⟨h,(congrArg e.symm read).trans (e.symm_apply_apply g)⟩

def parityDeckEquiv (sy : ∀ a b,E a b → E b a) (ir : ∀ a,¬E a a) :
    Deck (X := X) o ≃* paritySubgroup o e :=
  (MonoidHom.ofInjective (f := originalDeckHom X o e)
    (e.symm.injective.comp (ambient_deck_injective o sy ir))).trans
      (MulEquiv.subgroupCongr (original_deck_range o e))

theorem parity_deck_equiv_read (sy : ∀ a b,E a b → E b a) (ir : ∀ a,¬E a a)
    (g : Deck (X := X) o) :
    (parityDeckEquiv o e sy ir g).val = originalDeckHom X o e g := rfl

def parityCoset (j : Label (paritySubgroup o e) P) : Coset P :=
  representative P j.1 j.2.out.out⁻¹

def parityPeripheral (j : Label (paritySubgroup o e) P) : Subgroup (Deck (X := X) o) :=
  letI := redLabelAction o e P
  MulAction.stabilizer (Deck (X := X) o) (parityCoset o e P j)

theorem parity_coset_representatives (sy : ∀ a b,E a b → E b a) (ir : ∀ a,¬E a a)
    (c : Coset P) :
    letI := redLabelAction o e P
    ∃ (j : Label (paritySubgroup o e) P) (h : Deck (X := X) o), h • parityCoset o e P j = c := by
  let _ : MulAction (Deck (X := X) o) (Coset P) := redLabelAction o e P
  let B := paritySubgroup o e
  obtain ⟨⟨j,q⟩,eq⟩ := (original_coset_bijective B P).surjective c
  obtain ⟨h,read⟩ := (parityDeckEquiv o e sy ir).surjective q.out
  refine ⟨j,h,?_⟩
  change (originalDeckHom X o e h) • representative P j.1 j.2.out.out⁻¹ = c
  rw [←parity_deck_equiv_read o e sy ir,read]
  calc
    q.out.val • representative P j.1 j.2.out.out⁻¹ =
        originalCoset B P (representative (inducedPeripheral B P) j q.out) := by
      rw [original_coset_representative]
      rfl
    _ = c := by
      rw [own_rep (inducedPeripheral B P) ⟨j,q⟩]
      exact eq

theorem parity_peripheral_almost_malnormal (sy : ∀ a b,E a b → E b a) (ir : ∀ a,¬E a a)
    (separate : ∀ r s : Coset P,
      Infinite (MulAction.stabilizer G r ⊓ MulAction.stabilizer G s : Subgroup G) → r = s)
    (i j : Label (paritySubgroup o e) P) (h : Deck (X := X) o)
    (big : Infinite (parityPeripheral o e P i ⊓
      (parityPeripheral o e P j).map (MulAut.conj h).toMonoidHom : Subgroup _)) :
    i = j ∧ h ∈ parityPeripheral o e P i := by
  let _ : MulAction (Deck (X := X) o) (Coset P) := redLabelAction o e P
  let φ := originalDeckHom X o e
  let B := paritySubgroup o e
  let k := parityDeckEquiv o e sy ir h
  let s := parityCoset o e P i
  let t := parityCoset o e P j
  have same : (parityPeripheral o e P j).map (MulAut.conj h).toMonoidHom =
      MulAction.stabilizer (Deck (X := X) o) (h • t) :=
    (MulAction.stabilizer_smul_eq_stabilizer_map_conj h t).symm
  rw [same] at big
  let f : (parityPeripheral o e P i ⊓ MulAction.stabilizer (Deck (X := X) o) (h • t) : Subgroup _) →
      (MulAction.stabilizer G s ⊓ MulAction.stabilizer G (φ h • t) : Subgroup G) :=
    fun g => ⟨φ g.val,g.property⟩
  have inject := e.symm.injective.comp (ambient_deck_injective o sy ir)
  have cosets : s = φ h • t := separate s (φ h • t) (Infinite.of_injective f
    (fun a b eq => Subtype.ext (inject (congrArg Subtype.val eq))))
  let A := inducedPeripheral B P
  have i_read : originalCoset B P (representative A i 1) = s := by
    rw [original_coset_representative]
    simp [s,parityCoset]
  have j_read : originalCoset B P (representative A j k) = φ h • t := by
    rw [original_coset_representative]
    rfl
  have eq : representative A i 1 = representative A j k :=
    (original_coset_bijective B P).injective (i_read.trans (cosets.trans j_read.symm))
  have indices : i = j := congrArg Coset.label eq
  refine ⟨indices,?_⟩
  subst j
  exact cosets.symm

end
end WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.Cover.induced_label_finite
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube.parity_coset_representatives
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.DoubleDot.Cube.parity_peripheral_almost_malnormal
