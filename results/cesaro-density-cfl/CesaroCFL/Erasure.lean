import CesaroCFL.Grammar
import CesaroCFL.InputWeights

/-! Lifting a language through a letter map that can erase symbols. -/

namespace CesaroCFL

open Classical Filter
open scoped ENNReal Topology

set_option backward.isDefEq.respectTransparency false

variable {α β : Type}

/-- The inverse image under the map that drops letters sent to `none`. -/
def erasePreimage (g : α → Option β) (L : Language β) : Language α :=
  {w | w.filterMap g ∈ L}

private def eraseFiber (g : α → Option β) (v : List β) : Language α :=
  {w | w.filterMap g = v}

private def letterFiber (g : α → Option β) (b : Option β) : Language α :=
  {w | ∃ a, g a = b ∧ w = [a]}

private lemma isContextFree_letterFiber [Fintype α] (g : α → Option β) (b : Option β) :
    (letterFiber g b).IsContextFree := by
  let letters := (Finset.univ.filter (fun a => g a = b)).image (fun a => [a])
  have h : (↑letters : Set (List α)) = letterFiber g b := by
    ext w
    change w ∈ letters ↔ ∃ a, g a = b ∧ w = [a]
    simp [letters, eq_comm]
  exact (congrArg Language.IsContextFree h).mp (isContextFree_coe_finset letters)

private lemma isContextFree_eraseFiber_nil [Fintype α] (g : α → Option β) :
    (eraseFiber g []).IsContextFree := by
  suffices h : eraseFiber g [] = KStar.kstar (letterFiber g none) by
    rw [h]
    exact (isContextFree_letterFiber g none).kstar
  ext w
  change w.filterMap g = [] ↔ w ∈ KStar.kstar (letterFiber g none)
  rw [List.filterMap_eq_nil_iff, Language.mem_kstar]
  constructor
  · intro hw
    have flat (l : List α) : (l.map (fun a => [a])).flatten = l := by
      induction l with
      | nil => rfl
      | cons a l ih => simp [ih]
    refine ⟨w.map (fun a => [a]), (flat w).symm, ?_⟩
    intro v hv
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hv
    exact ⟨a, hw a ha, rfl⟩
  · rintro ⟨pieces, rfl, hp⟩ a ha
    obtain ⟨v, hv, hav⟩ := List.mem_flatten.mp ha
    obtain ⟨b, hb, rfl⟩ := hp v hv
    simpa using (List.mem_singleton.mp hav ▸ hb)

private lemma eraseFiber_cons (g : α → Option β) (b : β) (v : List β) :
    eraseFiber g (b :: v) =
      eraseFiber g [] * (letterFiber g (some b) * eraseFiber g v) := by
  ext w
  change w.filterMap g = b :: v ↔ w ∈ eraseFiber g [] * (letterFiber g (some b) * eraseFiber g v)
  rw [List.filterMap_eq_cons_iff, Language.mem_mul]
  constructor
  · rintro ⟨p,a,u,rfl,hp,ha,hu⟩
    exact ⟨p, List.filterMap_eq_nil_iff.mpr hp, a :: u,
      ⟨[a], ⟨a,ha,rfl⟩, u, hu, rfl⟩, rfl⟩
  · rintro ⟨p,hp,_,⟨_,⟨a,ha,rfl⟩,u,hu,rfl⟩,rfl⟩
    exact ⟨p,a,u,rfl,List.filterMap_eq_nil_iff.mp hp,ha,hu⟩

protected theorem _root_.Language.IsContextFree.erasePreimage [Fintype α] [Fintype β]
    (g : α → Option β) {L : Language β} (hL : L.IsContextFree) :
    (CesaroCFL.erasePreimage g L).IsContextFree := by
  let H : β → Language α := fun b => eraseFiber g [] * letterFiber g (some b)
  have hf (v : List β) : eraseFiber g v = substWord H v * eraseFiber g [] := by
    induction v with
    | nil => simp
    | cons b v ih => rw [eraseFiber_cons, substWord_cons, mul_assoc, ← ih, ← mul_assoc]
  have he : CesaroCFL.erasePreimage g L = substitute L H * eraseFiber g [] := by
    ext w
    constructor
    · intro hw
      have hmem : w ∈ eraseFiber g (w.filterMap g) := rfl
      rw [hf] at hmem
      obtain ⟨u,hu,v,hv,rfl⟩ := Language.mem_mul.mp hmem
      exact Language.append_mem_mul (show u ∈ substitute L H from ⟨_,hw,hu⟩) hv
    · rintro ⟨u,⟨v,hv,hu⟩,p,hp,rfl⟩
      have hmem : u ++ p ∈ eraseFiber g v :=
        (hf v).symm ▸ Language.append_mem_mul hu hp
      change (u ++ p).filterMap g ∈ L
      rw [show (u ++ p).filterMap g = v from hmem]
      exact hv
  rw [he]
  have hnil := isContextFree_eraseFiber_nil g
  exact (hL.substitute H (fun b => hnil.mul (isContextFree_letterFiber g (some b)))).mul hnil

private noncomputable def letterWeight (q : α → ℝ≥0∞) (g : α → Option β)
    (b : Option β) : ℝ≥0∞ :=
  ∑' a : {a // g a = b}, q a.val

private noncomputable def blankMass (q : α → ℝ≥0∞) (g : α → Option β) : ℝ≥0∞ :=
  (1 - letterWeight q g none)⁻¹

private lemma mass_eraseFiber_nil (q : α → ℝ≥0∞) (g : α → Option β) :
    mass q (eraseFiber g []) = blankMass q g := by
  let e : List {a // g a = none} ≃ {w : List α // w ∈ eraseFiber g []} := by
    apply Equiv.ofBijective (fun w => ⟨w.map Subtype.val, List.filterMap_eq_nil_iff.mpr (by
      intro a ha
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
      exact b.property)⟩)
    constructor
    · intro u v h
      exact List.map_injective_iff.mpr Subtype.val_injective (congrArg Subtype.val h)
    · rintro ⟨w,hw⟩
      let h := List.filterMap_eq_nil_iff.mp hw
      exact ⟨w.attachWith _ h, Subtype.ext (List.attachWith_map_subtype_val h)⟩
  unfold mass
  rw [← e.tsum_eq (fun w => weight q w.val)]
  change (∑' w : List {a // g a = none}, weight q (w.map Subtype.val)) = _
  simp only [weight_map]
  exact tsum_list_weight (q ∘ Subtype.val)

/-- A preimage of a nonempty word splits uniquely at its first retained letter. -/
private noncomputable def eraseConsEquiv (g : α → Option β) (b : β) (v : List β) :
    ({w : List α // w ∈ eraseFiber g []} × {a : α // g a = some b} ×
      {w : List α // w ∈ eraseFiber g v}) ≃ {w : List α // w ∈ eraseFiber g (b :: v)} := by
  apply Equiv.ofBijective (fun p => ⟨p.1.val ++ p.2.1.val :: p.2.2.val,
    List.filterMap_eq_cons_iff.mpr ⟨p.1.val, p.2.1.val, p.2.2.val, rfl,
      List.filterMap_eq_nil_iff.mp p.1.property, p.2.1.property, p.2.2.property⟩⟩)
  constructor
  · rintro ⟨⟨u,hu⟩,⟨a,ha⟩,⟨w,hw⟩⟩ ⟨⟨u',hu'⟩,⟨a',ha'⟩,⟨w',hw'⟩⟩ h
    have hwords : u ++ a :: w = u' ++ a' :: w' := congrArg Subtype.val h
    have takeBlank {p : List α} {c : α} {z : List α}
        (hp : p ∈ eraseFiber g []) (hc : g c = some b) :
        (p ++ c :: z).takeWhile (fun x => (g x).isNone) = p := by
      rw [List.takeWhile_append_of_pos (fun x hx => by
        rw [List.filterMap_eq_nil_iff.mp hp x hx]
        rfl)]
      simp [hc]
    have hu_eq : u = u' := by
      simpa only [takeBlank hu ha, takeBlank hu' ha'] using
        congrArg (List.takeWhile (fun x => (g x).isNone)) hwords
    subst u'
    obtain ⟨rfl,rfl⟩ := List.cons.inj (List.append_cancel_left hwords)
    rfl
  · rintro ⟨w,hw⟩
    obtain ⟨u,a,v',rfl,hu,ha,hv'⟩ := List.filterMap_eq_cons_iff.mp hw
    exact ⟨(⟨u,List.filterMap_eq_nil_iff.mpr hu⟩, ⟨a,ha⟩, ⟨v',hv'⟩), rfl⟩

private lemma mass_eraseFiber (q : α → ℝ≥0∞) (g : α → Option β) (v : List β) :
    mass q (eraseFiber g v) =
      blankMass q g * weight (fun b => blankMass q g * letterWeight q g (some b)) v := by
  induction v with
  | nil => simp [mass_eraseFiber_nil]
  | cons b v ih =>
    calc
      _ = ∑' p : {w : List α // w ∈ eraseFiber g []} × {a : α // g a = some b} ×
          {w : List α // w ∈ eraseFiber g v},
          weight q p.1.val * (q p.2.1.val * weight q p.2.2.val) := by
        rw [mass, ← (eraseConsEquiv g b v).tsum_eq (fun w => weight q w.val)]
        apply tsum_congr
        intro p
        change weight q (p.1.val ++ p.2.1.val :: p.2.2.val) = _
        rw [weight_append, weight_cons]
      _ = _ := by
        rw [tsum_prod_mul
          (fun u : {w : List α // w ∈ eraseFiber g []} => weight q u.val)
          (fun p : {a : α // g a = some b} × {w : List α // w ∈ eraseFiber g v} =>
            q p.1.val * weight q p.2.val),
          tsum_prod_mul (fun a : {a : α // g a = some b} => q a.val)
            (fun w : {w : List α // w ∈ eraseFiber g v} => weight q w.val)]
        change mass q (eraseFiber g []) * (letterWeight q g (some b) *
          mass q (eraseFiber g v)) = _
        rw [mass_eraseFiber_nil, ih, weight_cons]
        ac_rfl

private lemma mass_erasePreimage (q : α → ℝ≥0∞) (g : α → Option β) (L : Language β) :
    mass q (erasePreimage g L) =
      blankMass q g * mass (fun b => blankMass q g * letterWeight q g (some b)) L := by
  classical
  rw [mass_eq_tsum_ite]
  change (∑' w : List α, weight q w * (if w.filterMap g ∈ L then 1 else 0)) = _
  rw [← ENNReal.tsum_fiberwise
    (fun w : List α => weight q w * (if w.filterMap g ∈ L then 1 else 0)) (List.filterMap g)]
  have fiber (v : List β) :
      (∑' w : {w : List α // w.filterMap g = v},
        weight q w.val * (if w.val.filterMap g ∈ L then 1 else 0)) =
          mass q (eraseFiber g v) * (if v ∈ L then 1 else 0) := by
    simp_rw [fun w : {w : List α // w.filterMap g = v} => w.property]
    rw [ENNReal.tsum_mul_right]
    rfl
  change (∑' v : List β, ∑' w : {w : List α // w.filterMap g = v},
    weight q w.val * (if w.val.filterMap g ∈ L then 1 else 0)) = _
  simp_rw [fiber, mass_eraseFiber, mul_assoc]
  rw [ENNReal.tsum_mul_left, ← mass_eq_tsum_ite]

/-- Two distinguished letters become bits, and all other letters are erased. -/
noncomputable def binaryErasure (a b : α) (x : α) : Option Bool :=
  if x = a then some false else if x = b then some true else none

private lemma binaryErasure_eq_some_iff (a b : α) (hab : a ≠ b) (bit : Bool) (x : α) :
    binaryErasure a b x = some bit ↔ x = (if bit then b else a) := by
  cases bit <;> by_cases ha : x = a <;> by_cases hb : x = b <;>
    simp_all [binaryErasure]

private lemma keptLetterWeight (a b : α) (hab : a ≠ b) (q : ℝ≥0∞) (bit : Bool) :
    letterWeight (fun _ => q) (binaryErasure a b) (some bit) = q := by
  let x : {x // binaryErasure a b x = some bit} :=
    ⟨if bit then b else a, (binaryErasure_eq_some_iff a b hab bit _).mpr rfl⟩
  unfold letterWeight
  exact tsum_eq_single x (fun y hy => (hy
    (Subtype.ext ((binaryErasure_eq_some_iff a b hab bit y.val).mp y.property))).elim)

private lemma erasedLetterWeight [Fintype α] (a b : α) (hab : a ≠ b) (x : ℝ) :
    letterWeight (fun _ => ENNReal.ofReal x) (binaryErasure a b) none =
      ENNReal.ofReal (((Fintype.card α : ℝ) - 2) * x) := by
  classical
  have htwo : 2 ≤ Fintype.card α := Fintype.one_lt_card_iff.mpr ⟨a,b,hab⟩
  have hcard : Fintype.card {z // binaryErasure a b z = none} = Fintype.card α - 2 := by
    rw [Fintype.card_of_subtype (Finset.univ \ ({a,b} : Finset α))
      (fun z => by by_cases ha : z = a <;> by_cases hb : z = b <;>
        simp [Finset.mem_sdiff, binaryErasure, ha, hb, hab, Ne.symm hab]),
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Finset.card_pair_eq_two_iff.mpr hab]
  rw [letterWeight, tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    hcard, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    Nat.cast_sub htwo, Nat.cast_ofNat]

/-- The geometric parameter on a `d`-letter alphabet that induces parameter
`r` after keeping just two letters. -/
noncomputable def erasureParam (d r : ℝ) : ℝ :=
  d * r / (2 + (d - 2) * r)

private lemma erasureDen_pos {d r : ℝ} (hd : 2 ≤ d) (hr : 0 ≤ r) :
    0 < 2 + (d - 2) * r := by
  have := mul_nonneg (sub_nonneg.mpr hd) hr
  linarith

lemma erasureParam_mem {d r : ℝ} (hd : 2 ≤ d) (hr : 0 ≤ r ∧ r < 1) :
    0 ≤ erasureParam d r ∧ erasureParam d r < 1 := by
  have hden := erasureDen_pos hd hr.1
  unfold erasureParam
  refine ⟨div_nonneg (mul_nonneg (by linarith) hr.1) hden.le, (div_lt_one hden).2 ?_⟩
  linarith only [hr.2]

lemma erasureParam_tendsto {d : ℝ} (hd : 2 ≤ d) {r : ℕ → ℝ}
    (hr : Tendsto r atTop (𝓝 1)) : Tendsto (fun j => erasureParam d (r j)) atTop (𝓝 1) := by
  have hden : (2 : ℝ) + (d - 2) * 1 = d := by ring
  have hd0 : d ≠ 0 := by linarith
  have hden0 : (2 : ℝ) + (d - 2) * 1 ≠ 0 := hden.symm ▸ hd0
  have h := (tendsto_const_nhds (x := d)).mul hr |>.div
    ((tendsto_const_nhds (x := (2 : ℝ))).add ((tendsto_const_nhds (x := d - 2)).mul hr))
    hden0
  change Tendsto (fun j => d * r j / (2 + (d - 2) * r j)) atTop _ at h
  simpa [erasureParam, hden, hd0] using h

/-- With a geometric input length, erasing all but two letters changes only
the length parameter of the normalized Abel mean. -/
theorem abelMean_erasePreimage_binaryErasure [Fintype α] (L : Language Bool) (a b : α) (hab : a ≠ b)
    {r : ℝ} (hr : 0 ≤ r ∧ r < 1) :
    abelMean (proportion (erasePreimage (binaryErasure a b) L))
      (erasureParam (Fintype.card α) r) = abelMean (proportion L) r := by
  let : Nonempty α := ⟨a⟩
  let d : ℝ := Fintype.card α
  let s := erasureParam d r
  let den : ℝ := 2 + (d - 2) * r
  let g := binaryErasure a b
  have htwo : 2 ≤ Fintype.card α := Fintype.one_lt_card_iff.mpr ⟨a,b,hab⟩
  have hd : 2 ≤ d := by dsimp [d]; exact_mod_cast htwo
  have hd0 : 0 < d := by linarith
  have hs := erasureParam_mem hd hr
  have hden : 0 < den := erasureDen_pos hd hr.1
  have hq : 0 ≤ s/d := div_nonneg hs.1 hd0.le
  have hs_div : s / d = r / den := by
    change (d * r / den) / d = r / den
    field_simp [hd0.ne', hden.ne']
  have hremaining : 1 - (d-2)*(s/d) = 2 / den := by
    rw [hs_div]
    field_simp [hden.ne']
    simp [den]
  have hblank : blankMass (fun _ : α => ENNReal.ofReal (s/d)) g =
      ENNReal.ofReal (den/2) := by
    rw [blankMass, erasedLetterWeight a b hab (s/d), ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub 1 (mul_nonneg (sub_nonneg.mpr hd) hq)]
    change (ENNReal.ofReal (1 - (d-2)*(s/d)))⁻¹ = _
    rw [hremaining, ← ENNReal.ofReal_inv_of_pos (div_pos (by norm_num) hden), inv_div]
  have hkept (bit : Bool) :
      blankMass (fun _ : α => ENNReal.ofReal (s/d)) g *
          letterWeight (fun _ : α => ENNReal.ofReal (s/d)) g (some bit) =
        ENNReal.ofReal (r/2) := by
    rw [hblank, keptLetterWeight a b hab, hs_div,
      ← ENNReal.ofReal_mul (div_nonneg hden.le (by norm_num))]
    congr 1
    field_simp [hden.ne']
  have hbalance : (1-s)*(den/2) = 1-r := by
    change (1 - d*r/den)*(den/2) = 1-r
    field_simp [hden.ne']
    dsimp [den]
    ring
  change abelMean (proportion (erasePreimage g L)) s = _
  rw [abel_as_mass _ hs.1, abel_as_mass L hr.1, mass_erasePreimage,
    Fintype.card_bool, Nat.cast_ofNat]
  change (1-s) * (blankMass (fun _ : α => ENNReal.ofReal (s/d)) g *
    mass (fun bit => blankMass (fun _ : α => ENNReal.ofReal (s/d)) g *
      letterWeight (fun _ : α => ENNReal.ofReal (s/d)) g (some bit)) L).toReal = _
  simp_rw [hkept]
  have hden2 : 0 ≤ den/2 := div_nonneg hden.le (by norm_num)
  rw [ENNReal.toReal_mul, hblank, ENNReal.toReal_ofReal hden2, ← mul_assoc, hbalance]

end CesaroCFL
