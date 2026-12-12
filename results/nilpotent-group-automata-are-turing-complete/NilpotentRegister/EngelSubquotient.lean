import NilpotentRegister.ClassThree
import NilpotentRegister.Register

/-! A copy of the two-generator register group in a class-three quotient. -/

namespace NilpotentRegister

open Subgroup
open scoped Pointwise commutatorElement IsMulCommutative

section NormalForm

variable {Q : Type} [Group Q]

private theorem conj_eq_self {a b : Q} (h : Commute a b) : a * b * a⁻¹ = b := by
  rw [h.eq, mul_inv_cancel_right]

private theorem commutator_zpow_left {a b : Q} (h : Commute a ⁅a, b⁆) (n : ℤ) :
    ⁅a ^ n, b⁆ = ⁅a, b⁆ ^ n := by
  cases n with
  | ofNat n =>
    change ⁅a ^ (n : ℤ), b⁆ = ⁅a, b⁆ ^ (n : ℤ)
    simpa only [zpow_natCast] using (h.commutatorElement_pow_left n).symm
  | negSucc n =>
    simp only [zpow_negSucc]
    rw [commutatorElement_inv_left, ← commutatorElement_inv, ← h.commutatorElement_pow_left]
    simpa only [inv_inv] using conj_eq_self ((h.pow_pow (n + 1) (n + 1)).inv_left.inv_right)

private theorem commutator_zpow_right {a b : Q} (h : Commute b ⁅a, b⁆) (n : ℤ) :
    ⁅a, b ^ n⁆ = ⁅a, b⁆ ^ n := by
  calc
    ⁅a, b ^ n⁆ = ⁅b ^ n, a⁆⁻¹ := (commutatorElement_inv _ _).symm
    _ = _ := by
      have h' : Commute b ⁅b, a⁆ := by simpa using h.inv_right
      rw [commutator_zpow_left h' n, ← inv_zpow, commutatorElement_inv]

private theorem collectedForm (a b : Q)
    (hb : Commute b ⁅a,b⁆) (hd : ⁅a, ⁅a,b⁆⁆ ∈ Subgroup.center Q)
    {w : Q} (hw : w ∈ Subgroup.closure ({a,b} : Set Q)) :
    ∃ i j k n : ℤ, b ^ i * ⁅a,b⁆ ^ j * ⁅a, ⁅a,b⁆⁆ ^ k * a ^ n = w := by
  let c := ⁅a,b⁆
  let d := ⁅a,c⁆
  let C : Subgroup Q := Subgroup.closure ({b,c,d} : Set Q)
  have hB : b ∈ C := Subgroup.subset_closure (by simp)
  have hC : c ∈ C := Subgroup.subset_closure (by simp)
  have hD : d ∈ C := Subgroup.subset_closure (by simp)
  have hd' (x : Q) : Commute x d := Subgroup.mem_center_iff.mp hd x
  let f := (MulAut.conj a).toMonoidHom
  have hfb : f b = c * b := conj_eq_commutatorElement_mul
  have hfc : f c = d * c := conj_eq_commutatorElement_mul
  have hfd : f d = d := conj_eq_self (hd' a)
  have hnorm : a ∈ Subgroup.normalizer C := by
    rw [Subgroup.mem_normalizer_iff_map_conj_eq]
    change Subgroup.map f C = C
    refine le_antisymm ?_ ?_
    · change (Subgroup.closure ({b,c,d} : Set Q)).map f ≤ C
      rw [MonoidHom.map_closure, Subgroup.closure_le]
      rintro _ ⟨x, hx, rfl⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · rw [hfb]; exact C.mul_mem hC hB
      · rw [hfc]; exact C.mul_mem hD hC
      · rwa [hfd]
    · have hdmem : d ∈ C.map f := hfd ▸ Subgroup.mem_map_of_mem f hD
      have hcmem : c ∈ C.map f := by
        have he := (C.map f).mul_mem ((C.map f).inv_mem hdmem) (Subgroup.mem_map_of_mem f hC)
        simpa [hfc] using he
      have hbmem : b ∈ C.map f := by
        have he := (C.map f).mul_mem ((C.map f).inv_mem hcmem) (Subgroup.mem_map_of_mem f hB)
        simpa [hfb] using he
      apply (Subgroup.closure_le _).mpr
      intro t ht
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
      rcases ht with rfl | rfl | rfl
      · exact hbmem
      · exact hcmem
      · exact hdmem
  have hw' : w ∈ C ⊔ Subgroup.zpowers a := by
    refine (Subgroup.closure_le _).mpr ?_ hw
    intro y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with hya | hyb
    · rw [hya]
      exact Subgroup.mem_sup_right (Subgroup.mem_zpowers a)
    · rw [hyb]
      exact Subgroup.mem_sup_left hB
  rw [← SetLike.mem_coe, Subgroup.coe_mul_of_right_le_normalizer_left _
    _ (Subgroup.zpowers_le.mpr hnorm)] at hw'
  obtain ⟨u, hu, v, hv, rfl⟩ := hw'
  obtain ⟨n, rfl⟩ := hv
  have hcomm : IsMulCommutative C := by
    apply Subgroup.isMulCommutative_closure
    intro x hx y hy _
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact Commute.refl _
    · exact hb
    · exact hd' _
    · exact hb.symm
    · exact Commute.refl _
    · exact hd' _
    · exact (hd' _).symm
    · exact (hd' _).symm
    · exact Commute.refl _
  let B : C := ⟨b, hB⟩
  let C' : C := ⟨c, hC⟩
  let D : C := ⟨d, hD⟩
  have ht : Subgroup.closure ({B,C',D} : Set C) = ⊤ := by
    apply Subgroup.map_injective (f := C.subtype) Subtype.val_injective
    rw [MonoidHom.map_closure, Subgroup.map_top, Subgroup.range_subtype]
    exact congrArg Subgroup.closure (by simp [Set.image_insert_eq, Set.image_singleton, B, C', D])
  have hu' : (⟨u, hu⟩ : C) ∈ Subgroup.closure ({B,C',D} : Set C) :=
    ht.symm ▸ Subgroup.mem_top _
  have hset : ({B,C',D} : Set C) = {B,C'} ∪ {D} := by
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union]
    tauto
  rw [hset, Subgroup.closure_union, Subgroup.mem_sup] at hu'
  obtain ⟨s, hs, t, ht, hprod⟩ := hu'
  obtain ⟨i, j, rfl⟩ := Subgroup.mem_closure_pair.mp hs
  obtain ⟨k, rfl⟩ := Subgroup.mem_closure_singleton.mp ht
  exact ⟨i, j, k, n, congrArg (fun p : C => p.val * a ^ n) hprod⟩

private theorem collectedForm_eq_one (a b : Q)
    (hb : Commute b ⁅a,b⁆) (hd : ⁅a, ⁅a,b⁆⁆ ∈ Subgroup.center Q)
    (hinf : ¬IsOfFinOrder ⁅a, ⁅a,b⁆⁆)
    (i j k n : ℤ) (he : b ^ i * ⁅a,b⁆ ^ j * ⁅a, ⁅a,b⁆⁆ ^ k * a ^ n = 1) :
    i = 0 ∧ j = 0 ∧ k = 0 ∧ n = 0 := by
  let c := ⁅a,b⁆
  let d := ⁅a,c⁆
  have hd' (x : Q) : Commute x d := Subgroup.mem_center_iff.mp hd x
  have hi := injective_zpow_iff_not_isOfFinOrder.mpr hinf
  change b ^ i * c ^ j * d ^ k * a ^ n = 1 at he
  have hcn : Commute (a ^ n) c := by
    rw [eq_inv_of_mul_eq_one_right he]
    exact (((hb.zpow_left i).mul_left ((Commute.refl c).zpow_left j)).mul_left
      ((hd' c).symm.zpow_left k)).inv_left
  have hn : n = 0 := hi <| by
    change d ^ n = d ^ (0 : ℤ)
    rw [zpow_zero, ← show ⁅a ^ n, c⁆ = d ^ n from commutator_zpow_left (hd' a) n]
    exact hcn.commutator_eq
  subst n
  simp only [zpow_zero, mul_one] at he
  have commutator_collected (x y z : ℤ) :
      ⁅a,b ^ x * c ^ y * d ^ z⁆ = c ^ x * d ^ y := by
    rw [mul_assoc, commutatorElement_mul_right_eq_mul_conj,
      commutatorElement_mul_right_eq_mul_conj a (c ^ y) (d ^ z),
      ((hd' a).zpow_right z).commutator_eq, mul_one, mul_inv_cancel_right,
      commutator_zpow_right hb, commutator_zpow_right (hd' c)]
    calc
      c ^ x * b ^ x * d ^ y * (b ^ x)⁻¹ =
          c ^ x * (b ^ x * d ^ y * (b ^ x)⁻¹) := by simp only [mul_assoc]
      _ = _ := by rw [conj_eq_self ((hd' (b ^ x)).zpow_right y)]
  have hcd : c ^ i * d ^ j = 1 := by rw [← commutator_collected _ _ k, he, commutatorElement_one_right]
  have hdi : d ^ i = 1 := by
    rw [← commutator_zpow_right (a := a) (b := c) (hd' c)]
    have eh := congrArg (fun x => ⁅a,x⁆) hcd
    change ⁅a, c ^ i * d ^ j⁆ = ⁅a, 1⁆ at eh
    rw [commutatorElement_mul_right_eq_mul_conj, ((hd' a).zpow_right j).commutator_eq,
      mul_one, mul_inv_cancel_right, commutatorElement_one_right] at eh
    exact eh
  have h_i : i = 0 := hi (hdi.trans (zpow_zero d).symm)
  subst i
  simp only [zpow_zero, one_mul] at hcd he
  have h_j : j = 0 := hi (hcd.trans (zpow_zero d).symm)
  subst j
  simp only [zpow_zero, one_mul] at he
  exact ⟨rfl, rfl, hi (he.trans (zpow_zero d).symm), rfl⟩

end NormalForm

private theorem E.closure_pair : Subgroup.closure ({E.T,E.U} : Set E) = ⊤ := by
  apply Subgroup.map_injective (f := E.subtype) Subtype.val_injective
  rw [MonoidHom.map_closure, Subgroup.map_top, Subgroup.range_subtype, Set.image_insert_eq,
    Set.image_singleton]
  rfl

private theorem E.commute_U_commutator : Commute E.U ⁅E.T,E.U⁆ := by
  apply Subtype.ext
  decide

private theorem E.triple_not_isOfFinOrder : ¬IsOfFinOrder ⁅E.T, ⁅E.T,E.U⁆⁆ := by
  let z : E := ⁅E.T, ⁅E.T,E.U⁆⁆
  have hz : z.val = ⟨0, 0, 0, 2⟩ := rfl
  have hp (n : ℕ) : (z ^ n).val = ⟨0,0,0,2*(n : ℤ)⟩ := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ, Subgroup.coe_mul, ih, hz]
      apply Register.ext <;> simp
      ring
  intro h
  obtain ⟨n, hn, he⟩ := h.exists_pow_eq_one
  have hv : (z ^ n).val = (1 : Register) := congrArg Subtype.val he
  have hr : (2 : ℤ) * n = 0 := congrArg Register.r ((hp n).symm.trans hv)
  omega

/-- A pair with the defining commutator relations and a non-torsion triple
commutator generates a copy of E. -/
theorem exists_embedding_E {Q : Type} [Group Q] (h : lower Q 3 = ⊥) (a b : Q)
    (hb : ⁅b, ⁅a,b⁆⁆ = 1) (hinf : ¬IsOfFinOrder ⁅a, ⁅a,b⁆⁆) :
    ∃ f : E →* Q, Function.Injective f := by
  let x : E × Q := (E.T, a)
  let y : E × Q := (E.U, b)
  let S := Subgroup.closure ({x,y} : Set (E × Q))
  have hcE : ⁅E.T, ⁅E.T, E.U⁆⁆ ∈ Subgroup.center E :=
    lower_two_le_center
      ((Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le (n := 3)).mpr
        E.nilpotencyClass_eq_three.le)
      (triple_mem_lower_two _ _ _)
  have hcQ : ⁅a, ⁅a,b⁆⁆ ∈ Subgroup.center Q :=
    lower_two_le_center h (triple_mem_lower_two _ _ _)
  have hb' : Commute y ⁅x,y⁆ := by
    exact Prod.ext E.commute_U_commutator.eq (commutatorElement_eq_one_iff_mul_comm.mp hb)
  have hd' : ⁅x, ⁅x,y⁆⁆ ∈ Subgroup.center (E × Q) := by
    apply Subgroup.mem_center_iff.mpr
    intro t
    exact Prod.ext (Subgroup.mem_center_iff.mp hcE t.1) (Subgroup.mem_center_iff.mp hcQ t.2)
  let p := (MonoidHom.fst E Q).comp S.subtype
  let q := (MonoidHom.snd E Q).comp S.subtype
  have hp : Function.Surjective p := by
    apply MonoidHom.range_eq_top.mp
    change ((MonoidHom.fst E Q).comp S.subtype).range = ⊤
    rw [MonoidHom.range_comp, Subgroup.range_subtype]
    change (Subgroup.closure ({x,y} : Set (E × Q))).map (MonoidHom.fst E Q) = ⊤
    rw [MonoidHom.map_closure, Set.image_insert_eq, Set.image_singleton]
    exact E.closure_pair
  have hKer (s : S) (h : p s = 1 ∨ q s = 1) : s = 1 := by
    obtain ⟨i,j,k,n,he⟩ := collectedForm x y hb' hd' s.property
    have hnorm : i = 0 ∧ j = 0 ∧ k = 0 ∧ n = 0 := by
      rcases h with h | h
      · apply collectedForm_eq_one E.T E.U E.commute_U_commutator hcE E.triple_not_isOfFinOrder
        have h' := (congrArg (MonoidHom.fst E Q) he).trans h
        simp only [map_mul, map_zpow, map_commutatorElement] at h'
        exact h'
      · apply collectedForm_eq_one a b (commutatorElement_eq_one_iff_commute.mp hb) hcQ hinf
        have h' := (congrArg (MonoidHom.snd E Q) he).trans h
        simp only [map_mul, map_zpow, map_commutatorElement] at h'
        exact h'
    rcases hnorm with ⟨rfl, rfl, rfl, rfl⟩
    exact Subtype.ext (by simpa using he.symm)
  have hp' : Function.Injective p := (p.ker_eq_bot_iff).mp (le_antisymm
    (fun s hs => Subgroup.mem_bot.mpr (hKer s (Or.inl hs))) bot_le)
  have hq' : Function.Injective q := (q.ker_eq_bot_iff).mp (le_antisymm
    (fun s hs => Subgroup.mem_bot.mpr (hKer s (Or.inr hs))) bot_le)
  let e := MulEquiv.ofBijective p ⟨hp', hp⟩
  exact ⟨q.comp e.symm.toMonoidHom, hq'.comp e.symm.injective⟩

/-- A finitely generated torsion-free nilpotent group of class at least three
has a subgroup that maps onto E. -/
theorem exists_subgroup_surjective_E (N : Type) [Group N] [Group.FG N] [Group.IsNilpotent N]
    (ht : ∀ x : N, IsOfFinOrder x → x = 1) (hc : 3 ≤ Group.nilpotencyClass N) :
    ∃ (P : Subgroup N) (f : P →* E), Function.Surjective f := by
  obtain ⟨Q, _, π, hπ, h, z, hz, ht'⟩ := exists_classThree_quotient_with_infinite_cyclic_lower ht hc
  obtain ⟨a, b, hb, hinf⟩ := exists_engel_pair h z hz ht'
  obtain ⟨i, hi⟩ := exists_embedding_E h a b hb hinf
  let P := i.range.comap π
  let j := (π.domRestrict P).codRestrict i.range fun p => p.property
  have hj : Function.Surjective j := by
    rintro ⟨q, hq⟩
    obtain ⟨x, rfl⟩ := hπ q
    exact ⟨⟨x, hq⟩, rfl⟩
  let e := MulEquiv.ofBijective i.rangeRestrict
    ⟨fun _ _ he => hi (congrArg Subtype.val he), i.rangeRestrict_surjective⟩
  exact ⟨P, e.symm.toMonoidHom.comp j, e.symm.surjective.comp hj⟩

end NilpotentRegister
