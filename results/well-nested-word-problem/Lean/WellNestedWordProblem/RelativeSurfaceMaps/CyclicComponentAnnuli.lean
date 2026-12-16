import WellNestedWordProblem.RelativeSurfaceMaps.BoundaryRotation
import WellNestedWordProblem.RelativeSurfaceMaps.Annulus
import WNSurfaceGraphResiduePorts

/-! A list of nonzero powers in a cyclic group is covered by essential
annuli as soon as it has at least two peripheral cosets in total. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.Relative

open WellNestedWordProblem.SurfaceGraph.Seam WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.RelativeSurfaceMaps

namespace CyclicAnnuli

variable {I H : Type} [Fintype I] [Group H]
variable (n : I → ℕ)

private theorem repeat_divides (i : I) : n i ∣ repeatSize n :=
  Finset.dvd_prod_of_mem n (Finset.mem_univ i)

private theorem repeat_positive (positive : ∀ i, 0 < n i) : 0 < repeatSize n :=
  Finset.prod_pos (fun i _ => positive i)

private theorem positive_degree (positive : ∀ i, 0 < n i) (i : I) :
    0 < repeatSize n / n i := by
  have eq := Nat.mul_div_cancel' (repeat_divides n i)
  by_contra! empty
  rw [Nat.eq_zero_of_le_zero empty, Nat.mul_zero] at eq
  exact (repeat_positive n positive).ne' eq.symm

private def atEnd (move : Equiv.Perm (Directions n)) (a : Directions n)
    (k : Fin 2) : Directions n :=
  if k = 0 then a else move a

omit [Fintype I] in
private theorem end_injective (move : Equiv.Perm (Directions n))
    (moves : ∀ a, move a ≠ a) (a : Directions n) : Function.Injective (atEnd n move a) := by
  intro i j eq
  fin_cases i <;> fin_cases j
  · rfl
  · exact (moves a (by simpa [atEnd] using eq.symm)).elim
  · exact (moves a (by simpa [atEnd] using eq)).elim
  · rfl

private theorem representative_eq {g : H}
    (infinite : Function.Injective (fun t : ℤ => g ^ t))
    (a b : Directions n) (same : a.1 = b.1)
    (k : ℤ)
    (hit : (g ^ b.2.val)⁻¹ * (g ^ (repeatSize n)) ^ k * g ^ a.2.val ∈
      Subgroup.zpowers (g ^ (n b.1))) : a = b := by
  obtain ⟨i,x⟩ := a
  obtain ⟨j,y⟩ := b
  change i = j at same
  subst j
  obtain ⟨s, reads⟩ := hit
  change (g ^ (n i)) ^ s =
    (g ^ y.val)⁻¹ * (g ^ (repeatSize n)) ^ k * g ^ x.val at reads
  have equal := infinite (by
    simpa only [← zpow_natCast, ← zpow_mul, ← zpow_add, ← zpow_neg] using reads)
  obtain ⟨m,hm⟩ := Int.natCast_dvd_natCast.mpr (repeat_divides n i)
  have difference : (n i : ℤ) ∣ ((x.val : ℤ) - (y.val : ℤ)) := by
    refine ⟨s - m * k, ?_⟩
    rw [mul_sub, ← mul_assoc, ← hm]
    omega
  have modulo := Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr difference)
  have val : y.val = x.val := by
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt] using modulo
  exact congrArg (Sigma.mk i) (Fin.ext val.symm)

private theorem attach_of {g : H} :
    Annulus.attach g (FreeGroup.of Annulus.a) = g :=
  FreeGroup.lift_apply_of

private noncomputable def annulus {g : H}
    (infinite : Function.Injective (fun t : ℤ => g ^ t))
    (positive : ∀ i, 0 < n i) (move : Equiv.Perm (Directions n))
    (moves : ∀ a, move a ≠ a) (a : Directions n) :
    Hom (fun i => g ^ (n i)) Annulus.model.generators.boundary where
  hom := Annulus.attach (g ^ repeatSize n)
  faithful := Annulus.attach_injective _ (by
    intro x y eq
    have equal : (repeatSize n : ℤ) * x = (repeatSize n : ℤ) * y :=
      infinite (by simpa only [zpow_mul, zpow_natCast] using eq)
    exact mul_left_cancel₀ (by exact_mod_cast (repeat_positive n positive).ne') equal)
  port k := (atEnd n move a k).1
  degree k := repeatSize n / n (atEnd n move a k).1
  positive k := positive_degree n positive _
  sign := Annulus.plus
  turn k := g ^ (atEnd n move a k).2.val
  reads k := by
    rw [Annulus.direction, ← signed_map, attach_of]
    let b := atEnd n move a k
    have power : (g ^ (n b.1)) ^ (repeatSize n / n b.1) = g ^ repeatSize n := by
      rw [← pow_mul, Nat.mul_div_cancel' (repeat_divides n _)]
    have signedPower : (signed (Annulus.plus k) (g ^ (n b.1))) ^
        (repeatSize n / n b.1) = signed (Annulus.plus k) (g ^ repeatSize n) := by
      cases sign : Annulus.plus k <;> simp [signed, power]
    have commute : Commute (g ^ b.2.val) (signed (Annulus.plus k) (g ^ repeatSize n)) := by
      have h := (Commute.refl g).pow_pow b.2.val (repeatSize n)
      cases sign : Annulus.plus k
      · exact h.inv_right
      · exact h
    change _ = (g ^ b.2.val) * _ * (g ^ b.2.val)⁻¹
    rw [signedPower, commute.eq, mul_assoc, mul_inv_cancel, mul_one]
  essential i j x same hit := by
    obtain ⟨k,rfl⟩ := Annulus.all x
    rw [map_zpow,attach_of] at hit
    exact ⟨end_injective n move moves a (representative_eq n infinite _ _ same k hit),
      Annulus.spans j _⟩

private noncomputable def endsEquiv (move : Equiv.Perm (Directions n)) :
    ((_ : Directions n) × Fin 2) ≃ ((_ : Fin 2) × Directions n) where
  toFun q := ⟨q.2, atEnd n move q.1 q.2⟩
  invFun q := ⟨(atEnd n move.symm q.2 q.1), q.1⟩
  left_inv := by rintro ⟨a,j⟩; by_cases pos : j = 0 <;> simp [atEnd,pos]
  right_inv := by rintro ⟨j,a⟩; by_cases pos : j = 0 <;> simp [atEnd,pos]

private def directionFiber (p : I) :
    Ends (Sigma.fst : Directions n → I) p ≃ Fin (n p) where
  toFun := by rintro ⟨⟨i,a⟩,eq⟩; change i = p at eq; subst i; exact a
  invFun a := ⟨⟨p,a⟩,rfl⟩
  left_inv := by rintro ⟨⟨i,a⟩,eq⟩; change i = p at eq; subst i; rfl
  right_inv _ := rfl

private theorem ends_mass (move : Equiv.Perm (Directions n)) (p : I) :
    total (fun q : (_ : Directions n) × Fin 2 => (atEnd n move q.1 q.2).1)
      (fun q => repeatSize n / n (atEnd n move q.1 q.2).1) p = 2 * repeatSize n := by
  classical
  let e := restrictEquiv (endsEquiv n move) _ (fun q => q.2.1) (fun _ => rfl) p
  let f : Ends (fun q : (k : Fin 2) × Directions n => q.2.1) p ≃ Fin 2 × Fin (n p) := {
    toFun := fun q => (q.val.1, directionFiber n p ⟨q.val.2,q.property⟩)
    invFun := fun q => ⟨⟨q.1,((directionFiber n p).symm q.2).val⟩, ((directionFiber n p).symm q.2).property⟩
    left_inv := by
      intro ⟨⟨j,a⟩,h⟩
      have eq := congrArg Subtype.val
        ((directionFiber n p).symm_apply_apply (⟨a,h⟩ : Ends (Sigma.fst : Directions n → I) p))
      exact Subtype.ext (congrArg (Sigma.mk j) eq)
    right_inv := by intro q; exact Prod.ext rfl ((directionFiber n p).apply_symm_apply q.2) }
  rw [sum_over]
  calc _ = ∑ _ : Fin 2 × Fin (n p), repeatSize n / n p := by
           apply Fintype.sum_equiv (e.trans f)
           intro a
           have atPort : (atEnd n move a.val.1 a.val.2).1 = p := a.property
           exact congrArg (fun i => repeatSize n / n i) atPort
       _ = _ := by
           simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod,
             Fintype.card_fin, smul_eq_mul]
           rw [Nat.mul_assoc,Nat.mul_div_cancel' (repeat_divides n p)]

/-- Rotate the peripheral cosets and use one annulus for each coset.
Every port is covered a common positive number of times. -/
theorem admissible_of_powers (g : H)
    (infinite : Function.Injective (fun t : ℤ => g ^ t))
    (positive : ∀ i, 0 < n i) (many : 2 ≤ ∑ i,n i) :
    Nonempty (Admissible (fun i => g ^ (n i))) := by
  classical
  let U := Directions n
  let marked : U ≃ Rotation.Fiber (fun _ : U => ()) () :=
    ⟨fun a => ⟨a,rfl⟩, Subtype.val, fun _ => rfl, fun _ => rfl⟩
  have card : 2 ≤ Fintype.card U := by simpa [U,Fintype.card_sigma] using many
  let _ : Nontrivial U := Fintype.one_lt_card_iff_nontrivial.mp card
  let _ : Nontrivial (Rotation.Fiber (fun _ : U => ()) ()) :=
    (Equiv.nontrivial_congr marked).mp inferInstance
  let rotate := Rotation.turn (fun _ : U => ()) ()
  let move := marked.trans (rotate.trans marked.symm)
  have moves (a : U) : move a ≠ a := by
    intro eq
    apply Rotation.moves (fun _ : U => ()) () (marked a)
    simpa [move] using congrArg marked eq
  exact ⟨{
    V := U
    piece a := .orient 0 1 Annulus.K Annulus.model (annulus n infinite positive move moves a)
    sheets := 2 * repeatSize n
    pos := Nat.mul_pos (by decide) (repeat_positive n positive)
    uniform := ends_mass n move }⟩

end CyclicAnnuli
end WellNestedWordProblem.RelativeSurfaceMaps.Relative

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.Relative.CyclicAnnuli.admissible_of_powers
