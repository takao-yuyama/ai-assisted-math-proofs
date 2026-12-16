import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWallGeodesics

/-! A physical Artin hyperplane assigns two sides to ambient
vertices. The voltage tracks the full Artin coordinate, so a
translate of a hyperplane has its own side function. -/

namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

open WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.MalnormalSpecialQuotients.Canonical
noncomputable section

variable {L : Type} (E : L → L → Prop) (a : L) (q : Index E a)

private def voltageBit (b : L) (g : Artin E) : Bool :=
  open Classical in decide (b = a ∧ (QuotientGroup.mk g : Index E a) = q)

private def positive (b : L) : Equiv.Perm (Artin E × Bool) where
  toFun p := (p.1*gen E b,Bool.xor p.2 (voltageBit E a q b p.1))
  invFun p := (p.1*(gen E b)⁻¹,Bool.xor p.2 (voltageBit E a q b (p.1*(gen E b)⁻¹)))
  left_inv := by
    rintro ⟨g,s⟩
    refine Prod.ext (mul_inv_cancel_right _ _) ?_
    change Bool.xor (Bool.xor s (voltageBit E a q b g)) (voltageBit E a q b (g*gen E b*(gen E b)⁻¹)) = s
    rw [mul_inv_cancel_right]
    cases s <;> cases voltageBit E a q b g <;> rfl
  right_inv := by
    rintro ⟨g,s⟩
    refine Prod.ext (inv_mul_cancel_right _ _) ?_
    change Bool.xor (Bool.xor s (voltageBit E a q b (g*(gen E b)⁻¹))) (voltageBit E a q b (g*(gen E b)⁻¹)) = s
    cases s <;> cases voltageBit E a q b (g*(gen E b)⁻¹) <;> rfl

private theorem voltage_bit_commuting (g : Artin E) {b c : L} (comm : link E b c) :
    voltageBit E a q c (g*gen E b) = voltageBit E a q c g := by
  classical
  by_cases ca : c = a
  · subst c
    have contains : gen E b ∈ linkGroup E a :=
      Subgroup.subset_closure ⟨b,comm.elim Or.inr Or.inl,rfl⟩
    have coset : (QuotientGroup.mk (g*gen E b) : Index E a) = QuotientGroup.mk g :=
      QuotientGroup.mk_mul_of_mem g contains
    simp only [voltageBit,coset]
  · simp only [voltageBit,ca,false_and,decide_false]

private theorem positive_commute {b c : L} (comm : E b c) :
    Commute (positive E a q b) (positive E a q c) := by
  apply Equiv.ext
  rintro ⟨g,s⟩
  refine Prod.ext ?_ ?_
  · change g*gen E c*gen E b = g*gen E b*gen E c
    rw [mul_assoc,mul_assoc,(gen_commute comm).eq]
  · change Bool.xor (Bool.xor s (voltageBit E a q c g)) (voltageBit E a q b (g*gen E c)) =
      Bool.xor (Bool.xor s (voltageBit E a q b g)) (voltageBit E a q c (g*gen E b))
    rw [voltage_bit_commuting E a q g (Or.inr comm),voltage_bit_commuting E a q g (Or.inl comm)]
    cases s <;> cases voltageBit E a q b g <;> cases voltageBit E a q c g <;> rfl

private def reading : Artin E →* Equiv.Perm (Artin E × Bool) :=
  artinLift (fun b => (positive E a q b)⁻¹) (fun _ _ h => (positive_commute E a q h).inv_inv)

private def travel (g : Artin E) (p : Artin E × Bool) : Artin E × Bool :=
  (reading E a q g).symm p

private theorem travel_mul (g h : Artin E) (p : Artin E × Bool) :
    travel E a q (g*h) p = travel E a q h (travel E a q g p) := by
  rw [travel,map_mul]
  rfl

def crossesPhysical (b : L) (s : Bool) (g : Artin E) : Prop :=
  b = a ∧ (QuotientGroup.mk (origin E a g s) : Index E a) = q

private theorem travel_letter (b : L) (s : Bool) (g : Artin E) (t : Bool) :
    open Classical in travel E a q (letter E (b,s)) (g,t) =
      (g*letter E (b,s),if crossesPhysical E a q b s g then !t else t) := by
  classical
  cases s with
  | false =>
    change (reading E a q (gen E b)⁻¹).symm (g,t) = _
    rw [map_inv,reading,artinLift_gen,inv_inv]
    apply Prod.ext
    · rfl
    · change Bool.xor t (voltageBit E a q b (g*(gen E b)⁻¹)) = _
      by_cases h : b = a
      · subst b
        by_cases hit : (QuotientGroup.mk (g*(gen E a)⁻¹) : Index E a) = q <;>
          cases t <;> simp [voltageBit,crossesPhysical,origin,hit]
      · simp [voltageBit,crossesPhysical,h]
  | true =>
    change (reading E a q (gen E b)).symm (g,t) = _
    rw [reading,artinLift_gen]
    apply Prod.ext
    · rfl
    · change Bool.xor t (voltageBit E a q b g) = _
      by_cases h : b = a ∧ (QuotientGroup.mk g : Index E a) = q <;>
        cases t <;> simp [voltageBit,crossesPhysical,origin,h]

private theorem travel_first (g x : Artin E) (t : Bool) : (travel E a q x (g,t)).1 = g*x := by
  obtain ⟨w,rfl⟩ := represents E x
  induction w generalizing g t with
  | nil =>
    change ((reading E a q 1).symm (g,t)).1 = g*1
    rw [map_one,mul_one]
    rfl
  | cons d w ih =>
    obtain ⟨b,s⟩ := d
    rw [cons_eval,travel_mul,travel_letter,ih,mul_assoc]

def physicalSide (g : Artin E) : Bool :=
  (travel E a q g (1,false)).2

theorem physical_side_step (g : Artin E) (b : L) (s : Bool) :
    open Classical in physicalSide E a q (g*letter E (b,s)) =
      if crossesPhysical E a q b s g then !physicalSide E a q g else physicalSide E a q g := by
  classical
  have read : travel E a q g (1,false) = (g,physicalSide E a q g) :=
    Prod.ext ((travel_first E a q 1 g false).trans (one_mul g)) rfl
  conv => lhs; unfold physicalSide
  rw [travel_mul,read,travel_letter]

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWall.physical_side_step
