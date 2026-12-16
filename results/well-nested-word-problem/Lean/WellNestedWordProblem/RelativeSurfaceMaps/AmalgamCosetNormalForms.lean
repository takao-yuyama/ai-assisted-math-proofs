import Mathlib.GroupTheory.PushoutI
import Mathlib.GroupTheory.GroupAction.Quotient

/-! Normal forms of an amalgam describe two kinds of cosets. For a
coset of the edge group keep the whole reduced tail of the inverse
representative. For a vertex-group coset drop its first entry if that
entry is from this vertex group. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.AmalgamTree

open Monoid PushoutI

variable {K C : Type} [Group C] {F : K → Type} [∀ i, Group (F i)]
variable (φ : ∀ i, C →* F i)
local notation "H" => PushoutI φ

abbrev Middle := H ⧸ (PushoutI.base φ).range
abbrev Endpoint (i : K) := H ⧸ (PushoutI.of (φ := φ) i).range

def middle (g : H) : Middle φ := QuotientGroup.mk g

def endpoint (i : K) (g : H) : Endpoint φ i := QuotientGroup.mk g

theorem middle_eq {x y : H} :
    middle φ x = middle φ y ↔ x⁻¹ * y ∈ (PushoutI.base φ).range :=
  ⟨fun h => QuotientGroup.leftRel_apply.mp (Quotient.exact h),
    fun h => Quotient.sound (QuotientGroup.leftRel_apply.mpr h)⟩

theorem endpoint_eq (i : K) {x y : H} :
    endpoint φ i x = endpoint φ i y ↔ x⁻¹ * y ∈ (PushoutI.of (φ := φ) i).range :=
  ⟨fun h => QuotientGroup.leftRel_apply.mp (Quotient.exact h),
    fun h => Quotient.sound (QuotientGroup.leftRel_apply.mpr h)⟩

theorem base_in_factor (i : K) :
    (PushoutI.base φ).range ≤ (PushoutI.of (φ := φ) i).range := by
  rintro _ ⟨a,rfl⟩
  exact ⟨φ i a,PushoutI.of_apply_eq_base φ i a⟩

def target (i : K) : Middle φ → Endpoint φ i :=
  Quotient.lift (endpoint φ i) (fun _x _y eq =>
    (endpoint_eq φ i).mpr (base_in_factor φ i (QuotientGroup.leftRel_apply.mp eq)))

@[simp] theorem target_middle (i : K) (g : H) :
    target φ i (middle φ g) = endpoint φ i g := rfl

theorem target_move (i : K) (g : H) (m : Middle φ) :
    target φ i (g • m) = g • target φ i m := by
  induction m using Quotient.inductionOn
  rfl

variable [DecidableEq K] [∀ i, DecidableEq (F i)]
variable (d : NormalWord.Transversal φ)
local notation "W" => CoprodI.Word F

noncomputable def word (g : H) : NormalWord d := g⁻¹ • NormalWord.empty

@[simp] theorem word_prod (g : H) : (word φ d g).prod = g⁻¹ := by
  simp [word, NormalWord.prod_smul]

private theorem left_factor (i : K) (a : F i) (w : NormalWord d) :
    NormalWord.equivPair i (PushoutI.of (φ := φ) i a • w) =
      { NormalWord.equivPair i w with head := a * (NormalWord.equivPair i w).head } := by
  rw [NormalWord.summand_smul_def,Equiv.apply_symm_apply]

omit [DecidableEq K] [(i : K) → DecidableEq (F i)] in
private theorem pair_ext {i : K} {p q : NormalWord.Pair d i}
    (head : p.head = q.head) (tail : p.tail = q.tail) : p = q := by
  obtain ⟨⟨a,r,hr⟩,pr⟩ := p
  obtain ⟨⟨b,s,hs⟩,ps⟩ := q
  cases head
  cases tail
  rfl

noncomputable def middleWord : Middle φ → W :=
  Quotient.lift (fun g => (word φ d g).toWord) (by
    intro x y eq
    obtain ⟨a,ha⟩ := QuotientGroup.leftRel_apply.mp eq
    change (PushoutI.base φ) a = x⁻¹ * y at ha
    have inv : x⁻¹ = (PushoutI.base φ) a * y⁻¹ := by
      rw [ha,mul_assoc,mul_inv_cancel,mul_one]
    change (word φ d x).toWord = (word φ d y).toWord
    simp only [word,inv,mul_smul,NormalWord.base_smul_def])

@[simp] theorem middleWord_middle (x : H) :
    middleWord φ d (middle φ x) = (word φ d x).toWord := rfl

@[simp] theorem middleWord_root : middleWord φ d (middle φ 1) = CoprodI.Word.empty := by
  simp [word,NormalWord.empty]

theorem middleWord_injective : Function.Injective (middleWord φ d) := by
  intro x y
  refine Quotient.inductionOn₂ x y (fun g h => ?_)
  change middleWord φ d (middle φ g) = middleWord φ d (middle φ h) → middle φ g = middle φ h
  intro eq
  let a := (word φ d g).head * (word φ d h).head⁻¹
  have same : word φ d g = PushoutI.base φ a • word φ d h := by
    apply NormalWord.ext
    · rw [NormalWord.base_smul_def]
      change _ = a * (word φ d h).head
      simp [a,mul_assoc]
    · exact congrArg CoprodI.Word.toList eq
  have read := congrArg NormalWord.prod same
  simp only [NormalWord.prod_smul,word_prod] at read
  exact (middle_eq φ).mpr ⟨a,by rw [read,mul_assoc,inv_mul_cancel,mul_one]⟩

noncomputable def endpointWord (i : K) : Endpoint φ i → W :=
  Quotient.lift (fun g => (NormalWord.equivPair i (word φ d g)).tail) (by
    intro x y eq
    obtain ⟨a,ha⟩ := QuotientGroup.leftRel_apply.mp eq
    change PushoutI.of (φ := φ) i a = x⁻¹ * y at ha
    have inv : x⁻¹ = PushoutI.of (φ := φ) i a * y⁻¹ := by
      rw [ha,mul_assoc,mul_inv_cancel,mul_one]
    simp only [word,inv,mul_smul,left_factor])

@[simp] theorem endpointWord_endpoint (i : K) (x : H) :
    endpointWord φ d i (endpoint φ i x) = (NormalWord.equivPair i (word φ d x)).tail := rfl

theorem endpointWord_injective (i : K) : Function.Injective (endpointWord φ d i) := by
  intro x y
  refine Quotient.inductionOn₂ x y (fun g h => ?_)
  change endpointWord φ d i (endpoint φ i g) = endpointWord φ d i (endpoint φ i h) →
    endpoint φ i g = endpoint φ i h
  intro eq
  let a := (NormalWord.equivPair i (word φ d g)).head *
    (NormalWord.equivPair i (word φ d h)).head⁻¹
  have same : word φ d g = PushoutI.of (φ := φ) i a • word φ d h := by
    apply (NormalWord.equivPair i).injective
    rw [left_factor]
    apply pair_ext
    · simp [a,mul_assoc]
    · exact eq
  have read := congrArg NormalWord.prod same
  simp only [NormalWord.prod_smul,word_prod] at read
  exact (endpoint_eq φ i).mpr ⟨a,by rw [read,mul_assoc,inv_mul_cancel,mul_one]⟩


noncomputable def truncateWord (i : K) (w : CoprodI.Word F) : CoprodI.Word F :=
  (CoprodI.Word.equivPair i w).tail

theorem truncate_first_ne (i : K) (w : CoprodI.Word F) :
    (truncateWord i w).fstIdx ≠ some i := (CoprodI.Word.equivPair i w).fstIdx_ne

theorem truncate_of_first_ne (i : K) {w : CoprodI.Word F} (different : w.fstIdx ≠ some i) :
    truncateWord i w = w := congrArg CoprodI.Word.Pair.tail (CoprodI.Word.equivPair_eq_of_fstIdx_ne different)

private theorem truncate_cons (i : K) (a : F i) (w : CoprodI.Word F)
    (different : w.fstIdx ≠ some i) (nonunit : a ≠ 1) :
    truncateWord i (CoprodI.Word.cons a w different nonunit) = w := by
  have eq : (CoprodI.Word.equivPair i).symm (⟨a,w,different⟩ : CoprodI.Word.Pair F i) =
      CoprodI.Word.cons a w different nonunit := by
    rw [CoprodI.Word.equivPair_symm,CoprodI.Word.rcons,dite_eq_right nonunit]
  exact congrArg CoprodI.Word.Pair.tail ((CoprodI.Word.equivPair i).symm_apply_eq.mp eq).symm

theorem truncate_length (i : K) {w : CoprodI.Word F} (first : w.fstIdx = some i) :
    (truncateWord i w).toList.length + 1 = w.toList.length := by
  revert first
  cases w using CoprodI.Word.consRecOn with
  | empty => simp [CoprodI.Word.fstIdx,CoprodI.Word.empty]
  | cons j a w different nonunit ih =>
    intro first
    rw [CoprodI.Word.fstIdx_cons] at first
    obtain rfl := Option.some.inj first
    rw [truncate_cons]
    rfl


theorem target_word (i : K) (m : Middle φ) :
    endpointWord φ d i (target φ i m) = truncateWord i (middleWord φ d m) := by
  induction m using Quotient.inductionOn with
  | _ x =>
    let w := word φ d x
    change (CoprodI.Word.equivPair i (CoprodI.of (φ i w.head) • w.toWord)).tail =
      (CoprodI.Word.equivPair i w.toWord).tail
    rw [CoprodI.Word.equivPair_smul_same]

theorem middle_for_endpoint (i : K) (v : Endpoint φ i) :
    ∃ m : Middle φ, target φ i m = v ∧ middleWord φ d m = endpointWord φ d i v := by
  induction v using Quotient.inductionOn with
  | _ x =>
    let pair := NormalWord.equivPair i (word φ d x)
    let w : NormalWord d := ⟨pair.tail,1,pair.normalized⟩
    let m := middle φ w.prod⁻¹
    have hit : word φ d w.prod⁻¹ = w := NormalWord.prod_injective (by rw [word_prod,inv_inv])
    have read : middleWord φ d m = endpointWord φ d i (endpoint φ i x) :=
      congrArg (fun z : NormalWord d => z.toWord) hit
    refine ⟨m,endpointWord_injective φ d i ?_,read⟩
    rw [target_word,read]
    change truncateWord i pair.tail = pair.tail
    exact truncate_of_first_ne i pair.fstIdx_ne

end WellNestedWordProblem.RelativeSurfaceMaps.AmalgamTree

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.AmalgamTree.target_word
#print axioms WellNestedWordProblem.RelativeSurfaceMaps.AmalgamTree.middle_for_endpoint
