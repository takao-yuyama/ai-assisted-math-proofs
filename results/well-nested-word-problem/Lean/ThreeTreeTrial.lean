import ThreeTreeContour

/-! Central-coordinate accounting and contradiction for a discrete pair of contours. -/

namespace WellNestedWordProblem.ThreeTree

def Gates.selectedLeaves (g : Gates) (b : Nat) : Nat → Vertex → Nat
  | 0,v => (g.leaf v).chosen
  | h+1,v => nsum (List.range b) (fun i => g.selectedLeaves b h (i::v))

/-- Equal real leaf-block lengths turn the normalized mean into literal counting. -/
theorem Gates.count_mass {b : Nat} (hb : 0 < b) (g : Gates) (H E : Nat)
    (lengths : ∀ v, valid b v=true → v.length=H → (g.leaf v).length=E)
    (h d : Nat) (v : Vertex) (ok : valid b v=true) (level : v.length=d) (total : d+h=H) :
    mass b (g.vertexFraction H) h d v * (denominator b H*(E : Rat)) = (g.selectedLeaves b h v : Rat) := by
  induction h generalizing d v with
  | zero =>
    have same : d=H := by omega
    have leaf := lengths v ok (by omega)
    have L : 0 < (E : Rat) := Rat.natCast_pos.mpr (leaf ▸ (g.leaf v).pos)
    have S : (g.leaf v).fraction * (E : Rat) = ((g.leaf v).chosen : Rat) := by
      unfold Block.fraction
      rw [leaf, Rat.div_mul_cancel (Rat.ne_of_gt L)]
    have W : weight b H * denominator b H = 1 := Rat.div_mul_cancel (Rat.ne_of_gt (denominator_pos hb H))
    simp only [mass, selectedLeaves, vertexFraction, show v.length=H by omega, ite_true, same]
    grind
  | succ h ih =>
    change rsum (List.range b) _ * _ = (nsum (List.range b) _ : Rat)
    rw [← rsum_mul, nsum_rsum]
    apply rsum_eq
    intro i hi
    exact ih (d+1) (i::v) (valid_cons ok (List.mem_range.mp hi)) (by simp; omega) (by omega)

/-- Equal edge-block lengths and a strict bias bound suffice for all pure pairs. -/
structure Bias (g : Gates) (b h N K : Nat) : Prop where
  edge : ∀ v i, valid b v=true → v.length<h → i<b →
    (g.down (i::v)).length=N ∧ (g.up (i::v)).length=N ∧
    (g.down (i::v)).chosen ≤ (g.up (i::v)).chosen+K ∧ (g.up (i::v)).chosen ≤ (g.down (i::v)).chosen+K

theorem Bias.paired {g : Gates} {b h N K : Nat} (bias : Bias g b h N K) (small : K<N) : g.Paired b h := by
  intro v i hv lev ib pd pu
  obtain ⟨a,b,c,d⟩ := bias.edge v i hv lev ib
  exact equal_pure a b small c d pd pu

def Gates.central (g : Gates) (b h : Nat) : Nat := g.selectedLeaves b h []

theorem Gates.root_scale {b : Nat} (hb : 0<b) (g : Gates) (h E : Nat) (paired : g.Paired b h)
    (lengths : ∀ v, valid b v=true → v.length=h → (g.leaf v).length=E) :
    (g.colored b h paired).total * ((b^h*E : Nat) : Rat) = (g.central b h : Rat) := by
  have eqn := g.count_mass hb h E lengths h 0 [] rfl rfl (by simp)
  simpa only [Rat.natCast_mul, denominator, Colored.total, Gates.colored, Gates.central] using eqn

/-- The two scenarios share the same base-word grammar constants B and s. The scale
N, edge-coordinate tolerance K and concrete colorings may depend on the height. -/
structure Trial (B s h : Nat) where
  N : Nat
  K : Nat
  small : K<N
  binary : Gates
  ternary : Gates
  binaryBias : Bias binary 2 h N K
  ternaryBias : Bias ternary 3 h N K
  binaryLengths : ∀ v, valid 2 v=true → v.length=h → (binary.leaf v).length=N*3^h
  ternaryLengths : ∀ v, valid 3 v=true → v.length=h → (ternary.leaf v).length=N*2^h
  binaryCuts : binary.cost 2 h [] ≤ s
  ternaryCuts : ternary.cost 3 h [] ≤ s
  positiveBias : binary.central 2 h ≤ ternary.central 3 h+K
  negativeBias : ternary.central 3 h ≤ binary.central 2 h+K
  minSelected : N*(2^h*3^h) ≤ (2*B)*(binary.central 2 h+ternary.central 3 h)
  maxSelected : binary.central 2 h+ternary.central 3 h ≤ N*(2^h*3^h)

private theorem four_scale (x b p : Rat) : x*(4*b)*p = (2*b)*(x*(2*p)) := by grind

private theorem reorder_scale (x b p : Rat) : x*(2*(b*p)) = 2*p*(x*b) := by grind

/-- A fixed bound on selection changes and a fixed lower bound on the selected
fraction make one sufficiently tall pair of contours impossible. -/
theorem no_trial (B s : Nat) (posB : 0<B)
    (T : Trial B s (heightFor (1+4*s) (4*B))) : False := by
  let C := 1+4*s
  let L := 4*B
  let h := heightFor C L
  let P := T.N*(2^h*3^h)
  let A := T.binary.central 2 h
  let D := T.ternary.central 3 h
  let t₂ := T.binary.colored 2 h (T.binaryBias.paired T.small)
  let t₃ := T.ternary.colored 3 h (T.ternaryBias.paired T.small)
  have Kpos : 0<T.N := Nat.lt_of_le_of_lt (Nat.zero_le _) T.small
  have posP : 0 < (P : Rat) := Rat.natCast_pos.mpr (Nat.mul_pos Kpos (lattice_pos h))
  have bpow : 2^h*(T.N*3^h) = P := by dsimp [P]; grind
  have tpow : 3^h*(T.N*2^h) = P := by dsimp [P]; grind
  have A' := T.binary.root_scale (by decide : 0<2) h _ (T.binaryBias.paired T.small) T.binaryLengths
  have D' := T.ternary.root_scale (by decide : 0<3) h _ (T.ternaryBias.paired T.small) T.ternaryLengths
  rw [bpow] at A'
  rw [tpow] at D'
  change t₂.total * (P : Rat) = (A : Rat) at A'
  change t₃.total * (P : Rat) = (D : Rat) at D'
  let m := ((A : Rat)+(D : Rat))/(2*(P : Rat))
  have pos2P : 0 < 2*(P : Rat) := Rat.mul_pos (by decide) posP
  have scale : m*(2*(P : Rat)) = (A : Rat)+(D : Rat) :=
    Rat.div_mul_cancel (Rat.ne_of_gt pos2P)
  have posL : 0 < L := by dsimp [L]; omega
  have Llarge : (2 : Rat) ≤ (L : Rat) := Rat.natCast_le_natCast.mpr (by dsimp [L]; omega : 2 ≤ L)
  have LL : (L : Rat) = 4*(B : Rat) := by simp [L,Rat.natCast_mul]
  have lower : (P : Rat) ≤ (2*(B : Rat))*((A : Rat)+(D : Rat)) := by
    have q := Rat.natCast_le_natCast.mpr T.minSelected
    simpa only [P, A, D, Rat.natCast_add, Rat.natCast_mul, Rat.natCast_ofNat] using q
  have upper : (A : Rat)+(D : Rat) ≤ (P : Rat) := by
    have q := Rat.natCast_le_natCast.mpr T.maxSelected
    simpa only [A, D, Rat.natCast_add] using q
  have lo : 1 ≤ m*(L : Rat) := by
    apply Rat.le_of_mul_le_mul_right _ posP
    rw [Rat.one_mul, LL, four_scale, scale]
    exact lower
  have hi : m*(L : Rat) ≤ (L : Rat)-1 := by
    have half : m*2 ≤ 1 := by apply Rat.le_of_mul_le_mul_right _ posP; grind
    have x := Rat.mul_le_mul_of_nonneg_right half (show 0 ≤ (L : Rat) from Rat.natCast_nonneg)
    grind
  have bd : (A : Rat) ≤ (D : Rat)+(T.K : Rat) := by
    simpa only [Rat.natCast_add] using Rat.natCast_le_natCast.mpr T.positiveBias
  have db : (D : Rat) ≤ (A : Rat)+(T.K : Rat) := by
    simpa only [Rat.natCast_add] using Rat.natCast_le_natCast.mpr T.negativeBias
  have kbound : (T.K : Rat) ≤ weight 2 h * (2*(P : Rat)) := by
    have clear : weight 2 h * denominator 2 h = 1 :=
      Rat.div_mul_cancel (Rat.ne_of_gt (denominator_pos (by decide) h))
    have ratio : P = 2^h*(T.N*3^h) := bpow.symm
    have big : T.K ≤ 2*(T.N*3^h) := by
      have a := Nat.le_mul_of_pos_right T.N (Nat.pow_pos (a := 3) (by decide) (n := h))
      have s := T.small
      omega
    have z := Rat.natCast_le_natCast.mpr big
    rw [ratio]
    change weight 2 h * ((2^h : Nat) : Rat) = 1 at clear
    rw [Rat.natCast_mul, reorder_scale, clear, Rat.mul_one]
    simpa only [Rat.natCast_mul, Rat.natCast_ofNat] using z
  have near (t : Rat) (q : Rat) (r : Rat) (qt : t*(P : Rat)=q)
      (sum : m*(2*(P : Rat))=q+r) (qr : q≤r+(T.K : Rat)) (rq : r≤q+(T.K : Rat)) :
      -(weight 2 h) ≤ m-t ∧ m-t ≤ weight 2 h := by
    constructor <;> apply Rat.le_of_mul_le_mul_right _ pos2P <;> grind
  obtain ⟨blo,bhi⟩ := near t₂.total _ _ A' scale bd db
  obtain ⟨tlo,thi⟩ := near t₃.total _ _ D' (scale.trans (Rat.add_comm _ _)) db bd
  have bm : t₂.marked≤s := Nat.le_trans (T.binary.marked_le _ _ _) T.binaryCuts
  have tm : t₃.marked≤s := Nat.le_trans (T.ternary.marked_le _ _ _) T.ternaryCuts
  obtain ⟨ba⟩ := t₂.approx (by decide) m bm (C := C) (by dsimp [C]; omega) (a := 1)
    (by dsimp [C]; omega) (by simpa using blo) (by simpa using bhi)
  obtain ⟨ta⟩ := t₃.approx (by decide) m tm (C := C) (by dsimp [C]; omega) (a := 1)
    (by dsimp [C]; omega) (by simpa using tlo) (by simpa using thi)
  exact separation C L m lo hi ba ta

end WellNestedWordProblem.ThreeTree
