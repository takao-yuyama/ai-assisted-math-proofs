import NilpotentRegister.BlindGroupAutomaton
import Mathlib.Computability.RE

/-! An accepting finite run can be identified by primitive-recursive checks on a list of edges. -/

namespace NilpotentRegister
namespace EffectiveRuns

open Primrec

abbrev Difference := ℕ × ℕ

def value (d : Difference) : ℤ := (d.1 : ℤ) - d.2

def ofInt (z : ℤ) : Difference := (z.toNat, (-z).toNat)

theorem value_ofInt (z : ℤ) : value (ofInt z) = z := by
  simp only [value, ofInt]
  omega

def add (a b : Difference) : Difference := (a.1 + b.1, a.2 + b.2)

def mul (a b : Difference) : Difference :=
  (a.1 * b.1 + a.2 * b.2, a.1 * b.2 + a.2 * b.1)

theorem value_add (a b : Difference) : value (add a b) = value a + value b := by
  simp [value, add]
  ring

theorem value_mul (a b : Difference) : value (mul a b) = value a * value b := by
  simp [value, mul]
  ring

theorem primrec_add : Primrec₂ add :=
  (Primrec.pair (nat_add.comp (fst.comp fst) (fst.comp snd))
    (nat_add.comp (snd.comp fst) (snd.comp snd))).to₂

theorem primrec_mul : Primrec₂ mul :=
  (Primrec.pair
    (nat_add.comp (nat_mul.comp (fst.comp fst) (fst.comp snd))
      (nat_mul.comp (snd.comp fst) (snd.comp snd)))
    (nat_add.comp (nat_mul.comp (fst.comp fst) (snd.comp snd))
      (nat_mul.comp (snd.comp fst) (fst.comp snd)))).to₂

private abbrev Coordinates := Difference × Difference × Difference × Difference

private def ofRegister (g : Register) : Coordinates :=
  (ofInt g.x, ofInt g.p, ofInt g.q, ofInt g.r)

private def toRegister (c : Coordinates) : Register :=
  ⟨value c.1, value c.2.1, value c.2.2.1, value c.2.2.2⟩

private theorem toRegister_ofRegister (g : Register) : toRegister (ofRegister g) = g := by
  ext <;> simp [toRegister, ofRegister, value_ofInt]

private def product (a b : Coordinates) : Coordinates :=
  (add a.1 b.1, add a.2.1 b.2.1,
    add (add a.2.2.1 b.2.2.1) (mul (mul (2, 0) a.1) b.2.1),
    add (add (add a.2.2.2 b.2.2.2) (mul a.1 b.2.2.1)) (mul (mul a.1 a.1) b.2.1))

private theorem toRegister_product (a b : Coordinates) :
    toRegister (product a b) = toRegister a * toRegister b := by
  ext <;> (simp [toRegister, product, value_add, value_mul, pow_two] <;> norm_num [value])

private theorem primrec_product : Primrec₂ product := by
  let x₁ : Primrec (fun c : Coordinates × Coordinates => c.1.1) := fst.comp fst
  let x₂ : Primrec (fun c : Coordinates × Coordinates => c.2.1) := fst.comp snd
  let p₁ : Primrec (fun c : Coordinates × Coordinates => c.1.2.1) := fst.comp (snd.comp fst)
  let p₂ : Primrec (fun c : Coordinates × Coordinates => c.2.2.1) := fst.comp (snd.comp snd)
  let q₁ : Primrec (fun c : Coordinates × Coordinates => c.1.2.2.1) := fst.comp (snd.comp (snd.comp fst))
  let r₁ : Primrec (fun c : Coordinates × Coordinates => c.1.2.2.2) := snd.comp (snd.comp (snd.comp fst))
  let r₂ : Primrec (fun c : Coordinates × Coordinates => c.2.2.2.2) := snd.comp (snd.comp (snd.comp snd))
  let q₂' : Primrec (fun c : Coordinates × Coordinates => c.2.2.2.1) := fst.comp (snd.comp (snd.comp snd))
  exact (Primrec.pair (primrec_add.comp x₁ x₂)
    (Primrec.pair (primrec_add.comp p₁ p₂)
      (Primrec.pair
        (primrec_add.comp (primrec_add.comp q₁ q₂') (primrec_mul.comp
          (primrec_mul.comp (const (2, 0)) x₁) p₂))
        (primrec_add.comp (primrec_add.comp (primrec_add.comp r₁ r₂)
          (primrec_mul.comp x₁ q₂')) (primrec_mul.comp (primrec_mul.comp x₁ x₁) p₂))))).to₂

private def zeroCheck (a : Difference) : Bool := a.1 == a.2

private theorem zeroCheck_eq_true (a : Difference) : zeroCheck a = true ↔ value a = 0 := by
  simp [zeroCheck, value, sub_eq_zero]

private theorem primrec_zeroCheck : Primrec zeroCheck := Primrec.beq

private theorem primrec_and : Primrec₂ (fun a b : Bool => a && b) := Primrec.dom_finite _

private def identityCheck (a : Coordinates) : Bool :=
  zeroCheck a.1 && zeroCheck a.2.1 && zeroCheck a.2.2.1 && zeroCheck a.2.2.2

private theorem identityCheck_eq_true (a : Coordinates) :
    identityCheck a = true ↔ toRegister a = 1 := by
  simp [identityCheck, zeroCheck_eq_true, Register.ext_iff, toRegister, and_assoc]

private theorem primrec_identityCheck : Primrec identityCheck :=
  primrec_and.comp
    (primrec_and.comp
      (primrec_and.comp (primrec_zeroCheck.comp fst) (primrec_zeroCheck.comp (fst.comp snd)))
      (primrec_zeroCheck.comp (fst.comp (snd.comp snd))))
    (primrec_zeroCheck.comp (snd.comp (snd.comp snd)))

private def multiplyAll (f : X → Register) (l : List X) : Coordinates :=
  l.foldl (fun a x => product a (ofRegister (f x))) (ofRegister 1)

private theorem toRegister_multiplyAll (f : X → Register) (l : List X) :
    toRegister (multiplyAll f l) = (l.map f).prod := by
  have h (a : Coordinates) :
      toRegister (l.foldl (fun a x => product a (ofRegister (f x))) a) =
        toRegister a * (l.map f).prod := by
    induction l generalizing a with
    | nil => simp
    | cons x l ih =>
      simp [ih, toRegister_product, toRegister_ofRegister, mul_assoc]
  simp [multiplyAll, h, toRegister_ofRegister]

private theorem primrec_multiplyAll [Finite X] [Primcodable X] (f : X → Register) :
    Primrec (multiplyAll f) := by
  have hf : Primrec (fun x => ofRegister (f x)) := Primrec.dom_finite _
  exact list_foldl Primrec.id (const _) (primrec_product.comp
    (fst.comp snd) (hf.comp (snd.comp snd))).to₂

/-- The language of each finite blind E × E automaton is recursively enumerable. -/
theorem _root_.NilpotentRegister.BlindGroupAutomaton.rePred_mem_accepts
    {Alphabet : Type} [Primcodable Alphabet]
    (m : BlindGroupAutomaton Alphabet (E × E)) : REPred fun w => w ∈ m.accepts := by
  classical
  let _ : Fintype m.State := m.finiteState
  let _ : Fintype m.Edge := m.finiteEdge
  let _ : Primcodable m.State := Primcodable.ofEquiv (Fin (Fintype.card m.State)) (Fintype.equivFin _)
  let _ : Primcodable m.Edge := Primcodable.ofEquiv (Fin (Fintype.card m.Edge)) (Fintype.equivFin _)
  let propControl (l : List m.Edge) := (l.foldl m.advance (some m.start)).elim false m.final
  have hControl : Primrec propControl :=
    (Primrec.dom_finite (fun q : Option m.State => q.elim false m.final)).comp
      (list_foldl Primrec.id (const (some m.start))
        ((Primrec.dom_finite (fun p : Option m.State × m.Edge => m.advance p.1 p.2)).comp snd).to₂)
  have hWord : Primrec m.inputWord :=
    listFilterMap Primrec.id ((Primrec.dom_finite (fun e => (m.label e).1)).comp snd).to₂
  let weight₁ (e : m.Edge) : Register := ((m.label e).2.1 : E).val
  let weight₂ (e : m.Edge) : Register := ((m.label e).2.2 : E).val
  let check (w : List Alphabet) (l : List m.Edge) : Bool :=
    ((propControl l && (m.inputWord l == w)) &&
      identityCheck (multiplyAll weight₁ l)) && identityCheck (multiplyAll weight₂ l)
  have hCheck : Primrec₂ check := by
    refine ((primrec_and.comp
      (primrec_and.comp
        (primrec_and.comp (hControl.comp snd) (Primrec.beq.comp (hWord.comp snd) fst))
        ((primrec_identityCheck.comp (primrec_multiplyAll weight₁)).comp snd))
      ((primrec_identityCheck.comp (primrec_multiplyAll weight₂)).comp snd)).to₂).of_eq ?_
    intro w l
    rw [Bool.eq_iff_iff]
    simp only [check, Bool.and_eq_true, beq_iff_eq]
  have hWeight₁ (l : List m.Edge) :
      (l.map weight₁).prod = ((m.registerProduct l).1 : Register) := by
    let f : E × E →* Register := (Subgroup.subtype E).comp (MonoidHom.fst E E)
    change (l.map fun e => f (m.label e).2).prod = f (m.registerProduct l)
    rw [BlindGroupAutomaton.registerProduct, map_list_prod, List.map_map]
    rfl
  have hWeight₂ (l : List m.Edge) :
      (l.map weight₂).prod = ((m.registerProduct l).2 : Register) := by
    let f : E × E →* Register := (Subgroup.subtype E).comp (MonoidHom.snd E E)
    change (l.map fun e => f (m.label e).2).prod = f (m.registerProduct l)
    rw [BlindGroupAutomaton.registerProduct, map_list_prod, List.map_map]
    rfl
  have hAccepted (w : List Alphabet) : w ∈ m.accepts ↔ ∃ l, check w l = true := by
    rw [BlindGroupAutomaton.mem_accepts_iff]
    simp only [check, propControl, Bool.and_eq_true, beq_iff_eq, identityCheck_eq_true,
      toRegister_multiplyAll, hWeight₁, hWeight₂]
    refine exists_congr fun l => ?_
    constructor
    · rintro ⟨hq, hw, hp⟩
      rw [hp]
      exact ⟨⟨⟨hq, hw⟩, rfl⟩, rfl⟩
    · rintro ⟨⟨⟨hq, hw⟩, h₁⟩, h₂⟩
      exact ⟨hq, hw, Prod.ext (Subtype.ext h₁) (Subtype.ext h₂)⟩
  let search (w : List Alphabet) (n : ℕ) : Option Unit :=
    bif (Encodable.decode (α := List m.Edge) n).elim false (check w) then some () else none
  have hSearch : Primrec₂ search := by
    refine ((Primrec.cond (Primrec.option_casesOn (Primrec.decode.comp snd) (const false)
      (hCheck.comp (fst.comp fst) snd).to₂) (const (some ())) (const none)).to₂).of_eq ?_
    intro w n
    change (bif (Encodable.decode (α := List m.Edge) n).casesOn false (check w)
      then some () else none) = search w n
    unfold search
    cases Encodable.decode (α := List m.Edge) n <;> rfl
  have hRE := (Partrec.rfindOpt hSearch.to_comp).dom_re
  refine hRE.of_eq fun w => ?_
  rw [hAccepted, Nat.rfindOpt_dom]
  constructor
  · rintro ⟨n, u, hu⟩
    cases hd : Encodable.decode (α := List m.Edge) n with
    | none => simp [search, hd] at hu
    | some l =>
      cases hc : check w l with
      | false => simp [search, hd, hc] at hu
      | true => exact ⟨l, hc⟩
  · rintro ⟨l, hl⟩
    exact ⟨Encodable.encode l, (), by simp [search, hl]⟩

end EffectiveRuns
end NilpotentRegister
