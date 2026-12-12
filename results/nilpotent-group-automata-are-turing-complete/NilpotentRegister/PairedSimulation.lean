import NilpotentRegister.PairedRegister
import NilpotentRegister.ChangeRegister

/-! Simulation in the three-generator unitriangular register group. -/

namespace NilpotentRegister
namespace PairedRegister

open Program Relation
open RegularExpression (char)
open BlindSimulation (Action RightMul weight eval_clean powers eval_powers squares)

private theorem eval_star_char {G : Type} [Group G] (a g h : G) :
    Eval RightMul (char a).star g h ↔ ∃ n : ℕ, h = g * a ^ n := by
  change ReflTransGen (RightMul a) g h ↔ _
  constructor
  · intro ht
    induction ht with
    | refl => exact ⟨0, by simp⟩
    | tail _ he ih =>
      obtain ⟨n, rfl⟩ := ih
      exact ⟨n + 1, by simpa [RightMul, pow_succ, mul_assoc] using he⟩
  · rintro ⟨n, rfl⟩
    induction n with
    | zero => simpa only [pow_zero, mul_one] using
        (ReflTransGen.refl (r := RightMul a) (a := g))
    | succ n ih =>
      exact ih.tail (by simp [RightMul, pow_succ, mul_assoc])

private theorem eval_affine_weights {G : Type} [Group G] (a u b c v g h : G) :
    Eval RightMul ((char a).star * char u * char b * (char c).star * char v) g h ↔
      ∃ n m : ℕ, h = g * a ^ n * u * b * c ^ m * v := by
  simp only [eval_mul, eval_char, eval_star_char, RightMul]
  constructor
  · rintro ⟨_, ⟨_, ⟨_, ⟨_, ⟨n, rfl⟩, rfl⟩, rfl⟩, ⟨m, rfl⟩⟩, rfl⟩
    exact ⟨n, m, rfl⟩
  · rintro ⟨n, m, rfl⟩
    exact ⟨_, ⟨_, ⟨_, ⟨_, ⟨n, rfl⟩, rfl⟩, rfl⟩, ⟨m, rfl⟩⟩, rfl⟩

/-- In the interval between two tests, the change of register coordinates is
conjugation by the first test's weight. -/
private def affine (a b c d : ℕ) : Code pairedGroup :=
  (char (shift (-1) a)).star * char 1 * char (shiftBetweenTests 0 ((b : ℤ) - d)) *
    (char (shiftBetweenTests 1 (-(c : ℤ)))).star * char mark

private theorem eval_affine (a b c d : ℕ) :
    Simulates (pairedGroup.subtype : pairedGroup → E × E)
      (Eval RightMul (affine a b c d))
      (Eval RightMul ((TwoCounters.affine a b c d).map weight)) := by
  intro g h
  simp only [affine, TwoCounters.affine, RegularExpression.map, eval_affine_weights]
  have hp (n m : ℕ) :
      (↑(g * shift (-1) a ^ n * 1 * shiftBetweenTests 0 ((b : ℤ) - d) *
          shiftBetweenTests 1 (-(c : ℤ)) ^ m * mark) : E × E) =
        g.val * weight (.add (-1) a) ^ n * weight .testFst * weight (.add 0 ((b : ℤ) - d)) *
          weight (.add 1 (-(c : ℤ))) ^ m * weight .testSnd := by
    simp only [Subgroup.coe_mul, Subgroup.coe_pow, mul_one,
      coe_shiftBetweenTests, coe_shift, weight]
    have hpow (x : E × E) : (firstMark * x * firstMark⁻¹) ^ m =
        firstMark * x ^ m * firstMark⁻¹ := by
      exact (map_pow (MulAut.conj firstMark) x m).symm
    rw [hpow]
    rw [show (mark : E × E) = firstMark * (1, E.U) from Prod.ext (mul_one _).symm (one_mul _).symm]
    change g.val * (E.shift (-1), E.shift a) ^ n *
        (firstMark * (E.shift 0, E.shift ((b : ℤ) - d)) * firstMark⁻¹) *
        (firstMark * (E.shift 1, E.shift (-(c : ℤ))) ^ m * firstMark⁻¹) *
        (firstMark * (1, E.U)) =
      g.val * (E.shift (-1), E.shift a) ^ n * firstMark * (E.shift 0, E.shift ((b : ℤ) - d)) *
        (E.shift 1, E.shift (-(c : ℤ))) ^ m * (1, E.U)
    group
  constructor
  · rintro ⟨n, m, rfl⟩
    exact ⟨_, ⟨n, m, rfl⟩, hp _ _⟩
  · rintro ⟨_, ⟨n, m, rfl⟩, rfl⟩
    exact ⟨n, m, hp _ _⟩

private theorem map_choose {A B C : Type} (f : A → B) (p : C → Code A) (xs : List C) :
    (choose p xs).map f = choose (fun r => (p r).map f) xs := by
  induction xs <;> simp_all [choose, RegularExpression.map]

private noncomputable def compileOp {K : Type} [Fintype K] : NatCounters.Op K → Code pairedGroup
  | .add i n => affine (PrimeEncoding.prime i ^ n) 0 1 0
  | .sub i n => affine 1 0 (PrimeEncoding.prime i ^ n) 0
  | .test i => choose (fun r => affine 1 0 (PrimeEncoding.prime i) (r + 1) *
      affine (PrimeEncoding.prime i) (r + 1) 1 0) (List.range (PrimeEncoding.prime i - 1))

private theorem eval_compileOp {K : Type} [Fintype K] (op : NatCounters.Op K) :
    Simulates (pairedGroup.subtype : pairedGroup → E × E) (Eval RightMul (compileOp op))
      (Eval RightMul ((PrimeEncoding.compileOp op).map weight)) := by
  cases op with
  | add i n => exact eval_affine _ _ _ _
  | sub i n => exact eval_affine _ _ _ _
  | test i =>
    simp only [compileOp, PrimeEncoding.compileOp, map_choose, RegularExpression.map]
    intro g h
    simp only [eval_choose]
    constructor
    · rintro ⟨r, hr, hp⟩
      obtain ⟨z, hz, he⟩ := (Simulates.comp (eval_affine 1 0 (PrimeEncoding.prime i) (r + 1))
        (eval_affine (PrimeEncoding.prime i) (r + 1) 1 0) _ _).mp hp
      exact ⟨z, ⟨r, hr, hz⟩, he⟩
    · rintro ⟨z, ⟨r, hr, hz⟩, rfl⟩
      exact ⟨r, hr, (Simulates.comp (eval_affine 1 0 (PrimeEncoding.prime i) (r + 1))
        (eval_affine (PrimeEncoding.prime i) (r + 1) 1 0) _ _).mpr ⟨z, hz, rfl⟩⟩

private noncomputable def compile {K A : Type} [Fintype K]
    (p : Code (Option A × NatCounters.Op K)) : Code (Option A × pairedGroup) :=
  char (none, shift 1 0) *
    subst (fun (a, op) => char (a, 1) * silent (compileOp op)) p *
    char (none, shift (-1) 0)

private def encodeRun {A : Type} (s : List A × pairedGroup) := (s.1, s.2.val)

private theorem eval_read_silent {A G : Type} [Group G] (a : Option A) (p : Code G)
    (s t : List A × G) : Eval Action (char (a, 1) * silent p) s t ↔
      Labeled (Eval RightMul) (a, p) s t := by
  have hi : Simulates id (Eval RightMul p) (Eval RightMul p) := by intro x y; simp
  simpa [Action] using (hi.with_input (nop := 1) (fun x y => by simp [RightMul, eq_comm]) a s t)

private theorem eval_subst_eq {A B S : Type} (a : B → Rel S) (f : A → Code B)
    (p : Code A) (s t : S) : Eval a (subst f p) s t ↔ Eval (fun op => Eval a (f op)) p s t := by
  have hi (op : A) : Simulates id (Eval a (f op)) (Eval a (f op)) := by intro x y; simp
  simpa using eval_subst hi p s t

private theorem eval_prefix {K A : Type} [Fintype K] (p : Code (Option A × NatCounters.Op K)) :
    Simulates encodeRun (Eval Action (compile p))
      (Eval Action ((initializeCounters * PrimeEncoding.compile p * finalize).map
        fun (a, op) => (a, weight op))) := by
  have hm (p : Code (Option A × NatCounters.Op K)) :
      (PrimeEncoding.compile p).map (fun (a, op) => (a, weight op)) =
      subst (fun (a, op) => char (a, (1 : E × E)) *
        silent ((PrimeEncoding.compileOp op).map weight)) p := by
    induction p with
    | char e =>
      obtain ⟨a, op⟩ := e
      simp [PrimeEncoding.compile, subst, RegularExpression.map, silent,
        RegularExpression.map_map, Function.comp_def, weight, E.shift]
      rfl
    | zero => rfl
    | epsilon => rfl
    | plus p q hp hq =>
      change (PrimeEncoding.compile p).map _ + (PrimeEncoding.compile q).map _ = _
      rw [hp, hq]
      rfl
    | comp p q hp hq =>
      change (PrimeEncoding.compile p).map _ * (PrimeEncoding.compile q).map _ = _
      rw [hp, hq]
      rfl
    | star p hp =>
      change ((PrimeEncoding.compile p).map _).star = _
      rw [hp]
      rfl
  have hlabel (l : Option A × NatCounters.Op K) :
      Simulates encodeRun
        (Eval Action (char (l.1, 1) * silent (compileOp l.2)))
        (Eval Action (char (l.1, 1) * silent ((PrimeEncoding.compileOp l.2).map weight))) := by
    intro s t
    simp only [eval_read_silent l.1 (compileOp l.2)]
    exact (eval_compileOp l.2).with_input (nop := (1 : E × E))
      (fun x y => by simp [RightMul, eq_comm]) l.1 s t
  have hshift (a b : ℤ) (l : Option A) : Simulates encodeRun (Action (l, shift a b))
      (Action (l, weight (.add a b))) := by
    have he := eval_map_weights pairedGroup.subtype (char (l, shift a b))
    change Simulates encodeRun (Action (l, shift a b))
      (Action (l, (shift a b).val)) at he
    simpa only [coe_shift, weight] using he
  have hmid (s : List A × pairedGroup) (t : List A × (E × E)) :=
    eval_subst hlabel p s t
  have hmid' : Simulates encodeRun
      (Eval Action (subst (fun l => char (l.1, 1) * silent (compileOp l.2)) p))
      (Eval Action (subst (fun l => char (l.1, 1) *
        silent ((PrimeEncoding.compileOp l.2).map weight)) p)) := by
    intro s t
    simp_rw [eval_subst_eq Action (fun l : Option A × NatCounters.Op K =>
      char (l.1, 1) * silent (compileOp l.2))]
    exact hmid s t
  simp only [compile, initializeCounters, finalize, RegularExpression.map, hm]
  exact ((hshift 1 0 none).comp hmid').comp (hshift (-1) 0 none)

private theorem squares_nonneg_of_eval {A : Type} (p : Code (Option A × TwoCounters.Op))
    {w v : List A} {g : E × E} (h : Eval Action (p.map fun (a, op) => (a, weight op)) (w, 1) (v, g)) :
    0 ≤ (g.1 : Register).r ∧ 0 ≤ (g.2 : Register).r := by
  have hr := (eval_map (fun (a, op) => (a, weight op)) Action p _ _).mp h
  have hm := eval_of_preserves (fun s : List A × (E × E) => squares s.2) id
    (b := fun (a, op) => Action (a, weight op))
    (fun (a, op) {_ _} ⟨_, he⟩ => by
      change _ = _ at he
      rw [he]
      exact BlindSimulation.weight_increases_squares op _)
    (fun _ {_ _} he _ => he) p hr
  exact hm.1

private noncomputable def automatonCode {K A : Type} [Fintype K] (p : Code (Option A × NatCounters.Op K)) :
    Code (Option A × matrixGroup) :=
  (compile p * silent (powers mark)).map fun (a, g) => (a, toMatrixGroup g)

private theorem eval_automatonCode {K A : Type} [Fintype K] [DecidableEq K]
    (p : Code (Option A × NatCounters.Op K)) (w : List A) :
    Eval Action (automatonCode p) (w, 1) ([], 1) ↔
      Eval (Labeled NatCounters.Step) p (w, fun _ => 0) ([], fun _ => 0) := by
  let q := initializeCounters * PrimeEncoding.compile p * finalize
  rw [← eval_two_counters p w, ← BlindSimulation.eval_compile q w]
  have hmap := eval_map_weights toMatrixGroup (compile p * silent (powers mark))
    (w, 1) ([], 1)
  simp only [automatonCode, BlindSimulation.compile, eval_mul, Action, map_one]
    at hmap ⊢
  constructor
  · intro h
    obtain ⟨⟨v, t⟩, he, himage⟩ := hmap.mp h
    obtain ⟨⟨u, g⟩, hp, hc⟩ := (eval_mul _ _ _ _ _).mp he
    obtain ⟨hv, hpowers⟩ := (eval_silent RightMul _ u g (v, t)).mp hc
    obtain ⟨n, rfl⟩ := (eval_powers _ _ _).mp hpowers
    have huv : u = [] := hv.symm.trans (congrArg Prod.fst himage)
    have hpre := (eval_prefix p (w, 1) (u, g.val)).mpr ⟨(u, g), hp, rfl⟩
    have hnn := squares_nonneg_of_eval q hpre
    obtain ⟨hx₁, hx₂, hp₁, hq₁, hq₂, hrsum⟩ :=
      coordinates_eq_zero_of_toMatrixGroup_eq_one _ (congrArg Prod.snd himage)
    have hpow : (mark ^ n : pairedGroup).val = (E.mark n, E.mark n) := by
      simp [mark, generators, E.mark]
    have hprod : (g * mark ^ n).val = g.val * (E.mark n, E.mark n) := by
      rw [Subgroup.coe_mul, hpow]
    have hfirst : (g * mark ^ n).val.1 = g.val.1 * E.mark n := congrArg Prod.fst hprod
    have hsecond : (g * mark ^ n).val.2 = g.val.2 * E.mark n := congrArg Prod.snd hprod
    have hx₁' : (g.val.1 : Register).x = 0 := by
      rw [hfirst] at hx₁
      simpa [Register.mark] using hx₁
    have hx₂' : (g.val.2 : Register).x = 0 := by
      rw [hsecond] at hx₂
      simpa [Register.mark] using hx₂
    have hr₁ : ((g * mark ^ n).val.1 : Register).r = (g.val.1 : Register).r := by
      simp [hpow, hx₁', Register.mark]
    have hr₂ : ((g * mark ^ n).val.2 : Register).r = (g.val.2 : Register).r := by
      simp [hpow, hx₂', Register.mark]
    have ht : (g * mark ^ n).val = (1 : E × E) := by
      rw [hr₁, hr₂] at hrsum
      apply Prod.ext <;> apply Subtype.ext <;> apply Register.ext
      · exact hx₁
      · exact hp₁
      · exact hq₁
      · change ((g * mark ^ n).val.1 : Register).r = 0
        rw [hr₁]; omega
      · exact hx₂
      · exact (count_eq (g * mark ^ n)).symm.trans hp₁
      · exact hq₂
      · change ((g * mark ^ n).val.2 : Register).r = 0
        rw [hr₂]; omega
    have hg : g.val = (E.mark (-n), E.mark (-n)) := by
      have he : g.val * (E.mark n, E.mark n) = 1 := by simpa only [Subgroup.coe_mul, hpow] using ht
      exact (eq_inv_of_mul_eq_one_left he).trans (by simp [E.mark, zpow_neg])
    exact ⟨(u, g.val), hpre, (eval_clean _ _).mpr ⟨huv, -n, -n, hg⟩⟩
  · rintro ⟨⟨u, g⟩, hpre, hc⟩
    obtain ⟨rfl, a, b, rfl⟩ := (eval_clean _ _).mp hc
    obtain ⟨⟨v, t⟩, ht, he⟩ := (eval_prefix p (w, 1) ([], (E.mark a, E.mark b))).mp hpre
    obtain rfl : v = [] := congrArg Prod.fst he
    have hv : t.val = (E.mark a, E.mark b) := congrArg Prod.snd he
    have hab : a = b := by
      have hp := count_eq t
      rw [hv] at hp
      simpa [Register.mark] using hp
    subst b
    have ht' : t * mark ^ (-a) = 1 := by
      apply Subtype.ext
      rw [Subgroup.coe_mul, hv]
      simp [mark, generators, E.mark, zpow_neg]
    refine hmap.mpr ⟨([], 1), ⟨([], t), ht, (eval_silent RightMul _ _ _ _).mpr
      ⟨rfl, (eval_powers _ _ _).mpr ⟨-a, ht'.symm⟩⟩⟩, by simp⟩

/-- The class-three, three-generator register group recognizes exactly the RE languages. -/
theorem exists_blindGroupAutomaton_iff_isRecursivelyEnumerable {A : Type} [Finite A]
    (L : Language A) :
    (∃ m : BlindGroupAutomaton A matrixGroup, m.accepts = L) ↔ L.IsRecursivelyEnumerable := by
  constructor
  · rintro ⟨m, rfl⟩
    exact m.isRecursivelyEnumerable_accepts_of_hasREWordProblem
      (IntegerMatrices.hasREWordProblem_of_injective matrixGroup.subtype Subtype.val_injective
        (IntegerMatrices.hasREWordProblem_unitriangular 5))
  · intro hL
    let _ : Fintype A := Fintype.ofFinite A
    let _ : Primcodable A := Primcodable.ofEquiv (Fin (Fintype.card A)) (Fintype.equivFin A)
    obtain ⟨K, hk, hd, p, hp⟩ := Universal.exists_counter_program (show REPred (fun w => w ∈ L) from hL)
    let _ : Fintype K := hk
    let _ : DecidableEq K := hd
    let r := automatonCode p
    refine ⟨toFiniteControl (none, 1) r, ?_⟩
    ext w
    change (toFiniteControl (none, 1) r).Runs Action (w, 1) ([], 1) ↔ w ∈ L
    have hnop : ∀ s t : List A × matrixGroup, Action (none, 1) s t ↔ s = t := by
      rintro ⟨v, a⟩ ⟨w, b⟩
      simp [Action, RightMul, Labeled, Prod.ext_iff, eq_comm]
    rw [runs_toFiniteControl _ _ hnop]
    exact (eval_automatonCode p w).trans (hp w)

end PairedRegister

/-- Five-dimensional integer unitriangular group automata recognize exactly the RE languages. -/
theorem unitriangular_five_exists_blindGroupAutomaton_iff_isRecursivelyEnumerable
    {A : Type} [Finite A] (L : Language A) :
    (∃ m : BlindGroupAutomaton A (unitriangular 5), m.accepts = L) ↔
      L.IsRecursivelyEnumerable := by
  constructor
  · rintro ⟨m, rfl⟩
    exact m.isRecursivelyEnumerable_accepts_of_hasREWordProblem
      (IntegerMatrices.hasREWordProblem_unitriangular 5)
  · intro h
    obtain ⟨m, hm⟩ := (PairedRegister.exists_blindGroupAutomaton_iff_isRecursivelyEnumerable L).mpr h
    exact ⟨m.mapWeights PairedRegister.matrixGroup.subtype,
      (m.accepts_mapWeights _ Subtype.val_injective).trans hm⟩

end NilpotentRegister
