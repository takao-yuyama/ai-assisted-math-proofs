import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWordMetric
import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinSubgraphs

/-! Permuting and reversing signed Artin labels gives an isometry
of the word metric. A finite action on the labels admits a single
refinement of a voltage quotient equivariant for that action. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords

open WellNestedWordProblem.Geometry WellNestedWordProblem.MalnormalSpecialQuotients.Canonical
noncomputable section

variable {L M : Type} {E : L→L→Prop} {F : M→M→Prop}

def signedArtinMap (f : L→M) (s : L→Bool) (preserves : ∀ a b,E a b → F (f a) (f b)) :
    Artin E→*Artin F :=
  artinLift (fun a=>letter F (f a,s a)) (fun a b edge=>by
    have comm := gen_commute (preserves a b edge)
    cases ha : s a <;> cases hb : s b
    · exact comm.inv_inv
    · exact comm.inv_left
    · exact comm.inv_right
    · exact comm)

@[simp] theorem signed_artin_map_gen (f : L→M) (s : L→Bool)
    (preserves : ∀ a b,E a b → F (f a) (f b)) (a : L) :
    signedArtinMap f s preserves (gen E a)=letter F (f a,s a) :=
  artinLift_gen ..

def signedLetterMap (f : L→M) (s : L→Bool) (p : L×Bool) : M×Bool :=
  (f p.1,if p.2 then s p.1 else !(s p.1))

theorem signed_artin_map_letter (f : L→M) (s : L→Bool)
    (preserves : ∀ a b,E a b → F (f a) (f b)) (d : L×Bool) :
    signedArtinMap f s preserves (letter E d)=letter F (signedLetterMap f s d) := by
  obtain ⟨a,phase⟩ := d
  cases phase
  · change signedArtinMap f s preserves ((gen E a)⁻¹)=letter F (f a,!(s a))
    rw [map_inv,signed_artin_map_gen]
    cases s a <;> simp [letter,SquarePaths.signed]
  · exact signed_artin_map_gen f s preserves a

theorem signed_artin_map_word (f : L→M) (s : L→Bool)
    (preserves : ∀ a b,E a b → F (f a) (f b)) (word : Word L) :
    signedArtinMap f s preserves (eval E word)=eval F (word.map (signedLetterMap f s)) := by
  induction word with
  | nil => simp [nil_eval]
  | cons d tail ih => simp only [List.map_cons,cons_eval,map_mul,signed_artin_map_letter,ih]

def signedArtinEquiv (e : L≃M) (s : L→Bool) (preserves : ∀ a b,E a b ↔ F (e a) (e b)) :
    Artin E≃*Artin F := by
  let forward := signedArtinMap e s (fun a b=>(preserves a b).mp)
  let backward := signedArtinMap e.symm (fun b=>s (e.symm b))
    (fun a b h=>(preserves _ _).mpr (by simpa only [e.apply_symm_apply] using h))
  have readBack (a : L) :
      backward (letter F (e a,s a))=gen E a := by
    rw [show _ = _ from signed_artin_map_letter e.symm _ _ _]
    simp only [signedLetterMap,Equiv.symm_apply_apply]
    cases s a <;> rfl
  have readForward (b : M) :
      forward (letter E (e.symm b,s (e.symm b)))=gen F b := by
    rw [show _ = _ from signed_artin_map_letter e _ _ _]
    simp only [signedLetterMap,Equiv.apply_symm_apply]
    cases s (e.symm b) <;> rfl
  have right : forward.comp backward=MonoidHom.id (Artin F) := by
    apply Artin.hom_ext
    intro b
    change forward (backward (gen F b))=gen F b
    exact (congrArg forward (signed_artin_map_gen ..)).trans (readForward b)
  have left : backward.comp forward=MonoidHom.id (Artin E) := by
    apply Artin.hom_ext
    intro a
    change backward (forward (gen E a))=gen E a
    exact (congrArg backward (signed_artin_map_gen ..)).trans (readBack a)
  exact {
    toFun := forward
    invFun := backward
    left_inv := fun a=>DFunLike.congr_fun left a
    right_inv := fun b=>DFunLike.congr_fun right b
    map_mul' := forward.map_mul }

theorem signed_artin_map_contracts (f : L→M) (s : L→Bool)
    (preserves : ∀ a b,E a b → F (f a) (f b)) (x y : Artin E) :
    (wordMetric F).d (signedArtinMap f s preserves x) (signedArtinMap f s preserves y)≤(wordMetric E).d x y := by
  obtain ⟨w,read,_,size⟩ := geodesic_word E x y
  have saved := signed_artin_map_word f s preserves w
  rw [read,map_mul,map_inv] at saved
  change ArtinWords.size F _≤_
  rw [saved,←size]
  exact (size_le F _).trans_eq (List.length_map _)

theorem signed_artin_equiv_isometric (e : L≃M) (s : L→Bool)
    (preserves : ∀ a b,E a b ↔ F (e a) (e b)) (x y : Artin E) :
    (wordMetric F).d (signedArtinEquiv e s preserves x) (signedArtinEquiv e s preserves y)=(wordMetric E).d x y := by
  let h := signedArtinEquiv e s preserves
  apply Nat.le_antisymm
  · exact signed_artin_map_contracts e s (fun a b=>(preserves a b).mp) x y
  · have back := signed_artin_map_contracts e.symm (fun b=>s (e.symm b))
        (fun a b q=>(preserves _ _).mpr (by simpa only [e.apply_symm_apply] using q)) (h x) (h y)
    change (wordMetric E).d (h.symm (h x)) (h.symm (h y))≤_ at back
    simpa only [h.symm_apply_apply] using back

end
end WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords

namespace WellNestedWordProblem.MalnormalSpecialQuotients.Canonical

variable {A H Q : Type} [Group A] [Group H] [Group Q]

def invariantVoltage (action : H→*MulAut A) (ρ : A→*Q) : A→*(H→Q) where
  toFun x h := ρ (action h x)
  map_one' := funext (fun _=>by simp)
  map_mul' x y := funext (fun _=>by simp)

theorem invariant_voltage_reading (action : H→*MulAut A) (ρ : A→*Q) (h k : H) (x : A) :
    invariantVoltage action ρ (action h x) k=invariantVoltage action ρ x (k*h) := by
  change ρ (action k (action h x))=ρ (action (k*h) x)
  rw [map_mul]
  rfl

theorem invariant_voltage_refines_quotient (action : H→*MulAut A) (ρ : A→*Q) :
    (invariantVoltage action ρ).ker≤ρ.ker := by
  intro x h
  have atIdentity := congrFun (MonoidHom.mem_ker.mp h) 1
  simpa [invariantVoltage] using atIdentity

end WellNestedWordProblem.MalnormalSpecialQuotients.Canonical

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords.signed_artin_equiv_isometric
#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.Canonical.invariant_voltage_reading
