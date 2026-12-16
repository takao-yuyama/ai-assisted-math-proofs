import WellNestedWordProblem.MalnormalSpecialQuotients.CompletionReindex

/-! A canonical completion followed by a finite quotient of the
return labels is a finite permutation action. Its kernel is
expressed by the completed returns at every vertex. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.Canonical

variable {L V Q : Type} [Finite V] [Group Q] {E : L→L→Prop}
variable (X : Local E V) (π : Artin E→*Q)

noncomputable def finiteLifted (a : L) : Equiv.Perm (V×Q) where
  toFun p := (rotation (X.injective_edges a) p.1,p.2*π (stepWeight X a p.1))
  invFun p := ((rotation (X.injective_edges a)).symm p.1,
    p.2*(π (stepWeight X a ((rotation (X.injective_edges a)).symm p.1)))⁻¹)
  left_inv p := by simp
  right_inv p := by simp

private theorem finite_lifted_commute {a b : L} (edge : E a b) :
    Commute (finiteLifted X π a) (finiteLifted X π b) := by
  apply Equiv.ext
  rintro ⟨x,s⟩
  apply Prod.ext
  · exact congrArg (fun f : Equiv.Perm V => f x)
      (rotations_commute (X.injective_edges a) (X.injective_edges b) (X.corners a b edge)).eq
  · change s*π (stepWeight X b x)*π (stepWeight X a (rotation (X.injective_edges b) x)) =
        s*π (stepWeight X a x)*π (stepWeight X b (rotation (X.injective_edges a) x))
    have ab := X.corners a b edge
    simp only [stepWeight,displacement_independent _ _ ab,displacement_independent _ _ ab.symm,mul_assoc]
    have commute := (gen_commute edge).zpow_zpow (displacement (X.injective_edges a) x)
      (displacement (X.injective_edges b) x)
    exact congrArg (s*·) (by simpa only [map_mul] using (congrArg π commute.eq).symm)

noncomputable def finiteLiftedHom : Artin E→*Equiv.Perm (V×Q) :=
  artinLift (fun a => (finiteLifted X π a)⁻¹) (fun _ _ c => (finite_lifted_commute X π c).inv_inv)

noncomputable def finiteTravel (g : Artin E) (p : V×Q) : V×Q :=
  (finiteLiftedHom X π g).symm p

theorem finite_travel_mul (g h : Artin E) (p : V×Q) :
    finiteTravel X π (g*h) p=finiteTravel X π h (finiteTravel X π g p) := by
  rw [finiteTravel,map_mul]
  rfl

theorem finite_travel_gen (a : L) (p : V×Q) : finiteTravel X π (gen E a) p=finiteLifted X π a p := by
  unfold finiteTravel finiteLiftedHom
  rw [artinLift_gen]
  rfl

theorem finite_travel_inv_gen (a : L) (p : V×Q) :
    finiteTravel X π (gen E a)⁻¹ p=(finiteLifted X π a).symm p := by
  unfold finiteTravel finiteLiftedHom
  rw [map_inv,artinLift_gen,inv_inv]

theorem finite_travel_read_shift (g : Artin E) (p : V×Artin E) (s : Q) :
    finiteTravel X π g (p.1,s*π p.2)=((travel X g p).1,s*π (travel X g p).2) := by
  let f (p : V×Artin E) := (p.1,s*π p.2)
  change finiteTravel X π g (f p)=f (travel X g p)
  have plus (a : L) (p : V×Artin E) : finiteTravel X π (gen E a) (f p)=f (travel X (gen E a) p) := by
    rw [finite_travel_gen,travel_gen]
    apply Prod.ext
    · rfl
    · change s*π p.2*π (stepWeight X a p.1)=s*π (p.2*stepWeight X a p.1)
      rw [map_mul,mul_assoc]
  have minus (a : L) (p : V×Artin E) : finiteTravel X π (gen E a)⁻¹ (f p)=f (travel X (gen E a)⁻¹ p) := by
    rw [finite_travel_inv_gen,travel_inv_gen]
    apply Prod.ext
    · rfl
    · change s*π p.2*(π (stepWeight X a ((rotation (X.injective_edges a)).symm p.1)))⁻¹ =
        s*π (p.2*(stepWeight X a ((rotation (X.injective_edges a)).symm p.1))⁻¹)
      rw [map_mul,map_inv,mul_assoc]
  have mem : g∈Subgroup.closure (Set.range (gen E)) := by
    rw [show Subgroup.closure (Set.range (gen E))=⊤ from PresentedGroup.closure_range_of _]
    trivial
  induction mem using Subgroup.closure_induction_right generalizing p with
  | one => rw [finiteTravel,map_one,travel_one]; rfl
  | mul_right _ _ _ h ih =>
    obtain ⟨a,rfl⟩ := h
    rw [finite_travel_mul,travel_mul,ih,plus]
  | mul_inv_cancel _ _ _ h ih =>
    obtain ⟨a,rfl⟩ := h
    rw [finite_travel_mul,travel_mul,ih,minus]

theorem finite_travel_read (g : Artin E) (p : V×Artin E) :
    finiteTravel X π g (p.1,π p.2)=((travel X g p).1,π (travel X g p).2) := by
  simpa only [one_mul] using finite_travel_read_shift X π g p 1

theorem mem_finite_completion_kernel (g : Artin E) :
    g∈(finiteLiftedHom X π).ker ↔ ∀ v : V, (travel X g (v,1)).1=v ∧ π (travel X g (v,1)).2=1 := by
  constructor
  · intro all v
    have fixed : finiteTravel X π g (v,π 1)=(v,1) := by
      unfold finiteTravel
      rw [show finiteLiftedHom X π g=1 from all,map_one]
      rfl
    rw [finite_travel_read X π g (v,1)] at fixed
    exact ⟨congrArg Prod.fst fixed,congrArg Prod.snd fixed⟩
  · intro local_
    change finiteLiftedHom X π g=1
    have acts : (finiteLiftedHom X π g)⁻¹=1 := by
      apply Equiv.ext
      rintro ⟨v,q⟩
      have read := finite_travel_read_shift X π g (v,1) q
      rw [map_one,mul_one,(local_ v).1,(local_ v).2,mul_one] at read
      exact read
    simpa only [inv_inv,inv_one] using congrArg Inv.inv acts

end WellNestedWordProblem.MalnormalSpecialQuotients.Canonical

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.Canonical.mem_finite_completion_kernel
