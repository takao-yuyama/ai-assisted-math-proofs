import GroupComparisons

/-! Comparisons may select digits from different pools in the *same* ambient
group. Screening all preceding ambient products avoids any passage to factor
quotients, including when the two pools meet in a large subgroup. -/

namespace TreeAdjoiningLanguages.VaryingComparisons

open MullerSchupp.GroupComparisons
variable {G : Type} [GroupLaw G]
local infixl:70 " ⋆ " => GroupLaw.mul
local prefix:max "ι" => GroupLaw.inv
local notation "𝟙" => GroupLaw.one

def bitValue (x : G) (b : Bool) : G := if b then x else 𝟙

def bitsOf : (n : Nat) → (Fin n → Bool) → Bits n
  | 0, _ => ()
  | n+1, b => (bitsOf n (fun i => b i.castSucc), b (Fin.last n))

theorem bitsOf_injective (n : Nat) {a b : Fin n → Bool} (eq : bitsOf n a = bitsOf n b) : a = b := by
  induction n with
  | zero => funext i; exact Fin.elim0 i
  | succ n ih =>
    have early := ih (congrArg Prod.fst eq)
    have last := congrArg Prod.snd eq
    funext i
    exact Fin.lastCases last (fun j => congrFun early j) i

private theorem append_product (u v : List G) : wordProduct (u ++ v) = wordProduct u ⋆ wordProduct v := by
  induction u with
  | nil => simp [wordProduct]
  | cons x xs ih => simp [wordProduct,ih,GroupLaw.assoc]

def rowValue {m : Nat} (digits : Fin m → G) (bits : Fin m → Bool) : G :=
  wordProduct (List.ofFn fun i => bitValue (digits i) (bits i))

theorem explicit_digits {pool : List G} {m : Nat} {f : Bits m → G} (ord : OrderedCode pool m f) :
    ∃ digits : Fin m → G, (∀ i, digits i ∈ pool) ∧ ∀ bits, rowValue digits bits = f (bitsOf m bits) := by
  induction ord with
  | zero =>
    refine ⟨Fin.elim0,fun i => Fin.elim0 i,?_⟩
    intro b
    simp [rowValue,wordProduct]
  | @next n f old x chosen ih =>
    obtain ⟨digits,inside,rep⟩ := ih
    let more : Fin (n+1) → G := Fin.lastCases x digits
    refine ⟨more, fun i => Fin.lastCases (by simpa [more] using chosen) (fun j => by simpa [more] using inside j) i,?_⟩
    intro b
    rw [rowValue,List.ofFn_succ_last,append_product]
    have first := rep (fun i => b i.castSucc)
    simp only [more,Fin.lastCases_castSucc,Fin.lastCases_last,wordProduct,GroupLaw.mul_one]
    rw [← rowValue, first]
    cases bit : b (Fin.last n) <;> simp [bitsOf,bit,bitValue,appendBit]

inductive Chosen (m : Nat) : List (List G) → List (Bits m → G) → Prop where
  | nil : Chosen m [] []
  | cons (first : OrderedCode pool m f) (rest : Chosen m pools fs) :
      Chosen m (pool :: pools) (f :: fs)

/-- Lists of comparisons are newest first, products chronological. -/
theorem variable_codes (pools : List (List G)) (m : Nat)
    (distinct : ∀ pool ∈ pools, pool.Nodup)
    (room : ∀ pool ∈ pools, 2 ^ (2*m*pools.length-1) < pool.length) :
    ∃ (codes : List (Bits m → G)) (ranges : List (List G)), Chosen m pools codes ∧
      (histories ranges).length = (2^m * 2^m)^pools.length ∧
      ∀ rows pairs, Run codes rows pairs → Possible pairs ranges ∧
        (comparisonProduct pairs = 𝟙 ↔ ∀ row ∈ rows, row.1 = row.2) := by
  induction pools with
  | nil =>
    refine ⟨[],[],.nil,by simp [histories],?_⟩
    intro rows pairs run
    cases run
    exact ⟨.nil,by simp [comparisonProduct]⟩
  | cons pool prev ih =>
    have dom h (mem : h ∈ prev) := List.mem_cons_of_mem pool mem
    obtain ⟨fs,rs,choices,size,ok⟩ := ih (fun p hp => distinct p (dom _ hp)) (by
      intro p hp
      apply Nat.lt_of_le_of_lt _ (room p (dom _ hp))
      apply Nat.pow_le_pow_right (by decide)
      simp only [List.length_cons, Nat.mul_succ]
      omega)
    let bad := (histories rs).map GroupLaw.inv
    obtain ⟨f,values,ord,sep,count,covered⟩ := ordered_code_exists pool bad (distinct _ (by simp)) m (by
      intro k hk
      simp only [bad,List.length_map,size]
      exact Nat.lt_of_le_of_lt (uniform_room m (pool :: prev).length prev.length k (by simp) hk)
        (room _ (by simp)))
    refine ⟨f :: fs,values :: rs,.cons ord choices,?_,?_⟩
    · rw [history_size,count,size,List.length_cons,Nat.pow_succ]
    · intro rows pairs run
      cases run with
      | cons _ i j part =>
        obtain ⟨possible,accepted⟩ := ok _ _ part
        refine ⟨.cons (covered i) (covered j) possible,?_⟩
        rw [comparisonProduct,newest_comparison sep i j _ (by
          exact List.mem_map.mpr ⟨_, product_in_histories possible,rfl⟩),accepted]
        simp [and_comm]

structure Four (m : Nat) (a b : List G) where
  first : Fin m → G
  second : Fin m → G
  third : Fin m → G
  fourth : Fin m → G
  inFirst : ∀ i, first i ∈ a
  inSecond : ∀ i, second i ∈ b
  inThird : ∀ i, third i ∈ a
  inFourth : ∀ i, fourth i ∈ b
  check : ∀ x₀ x₁ y₁ y₂ x₂ x₃ y₃ y₄ : Fin m → Bool,
    ((difference (rowValue first x₀) (rowValue first x₁) ⋆
      difference (rowValue second y₁) (rowValue second y₂)) ⋆
      difference (rowValue third x₂) (rowValue third x₃)) ⋆
      difference (rowValue fourth y₃) (rowValue fourth y₄) = 𝟙 ↔
    x₀=x₁ ∧ y₁=y₂ ∧ x₂=x₃ ∧ y₃=y₄

theorem four_exists (m : Nat) (a b : List G) (na : a.Nodup) (nb : b.Nodup)
    (ha : 2^(8*m-1) < a.length) (hb : 2^(8*m-1) < b.length) : Nonempty (Four m a b) := by
  obtain ⟨_,_,chosen,_,works⟩ := variable_codes [b,a,b,a] m
    (by intro p hp; simp at hp; rcases hp with rfl|rfl|rfl|rfl <;> assumption)
    (by intro p hp; simp at hp; simp only [List.length_cons,List.length_nil];
        have arith : 2*m*4 = 8*m := by omega
        rcases hp with rfl|rfl|rfl|rfl <;> first | exact (arith ▸ ha) | exact (arith ▸ hb))
  cases chosen with | cons of4 c =>
    cases c with | cons of3 c =>
      cases c with | cons of2 c =>
        cases c with | cons of1 c =>
          cases c
          obtain ⟨g1,m1,e1⟩ := explicit_digits of1
          obtain ⟨g2,m2,e2⟩ := explicit_digits of2
          obtain ⟨g3,m3,e3⟩ := explicit_digits of3
          obtain ⟨g4,m4,e4⟩ := explicit_digits of4
          refine ⟨⟨g1,g2,g3,g4,m1,m2,m3,m4,?_⟩⟩
          intro x0 x1 y1 y2 x2 x3 y3 y4
          have test := (works _ _ (Run.cons _ (bitsOf m y3) (bitsOf m y4) (Run.cons _ (bitsOf m x2) (bitsOf m x3)
            (Run.cons _ (bitsOf m y1) (bitsOf m y2) (Run.cons _ (bitsOf m x0) (bitsOf m x1) Run.nil))))).2
          simp only [comparisonProduct,GroupLaw.one_mul,List.forall_mem_cons,List.not_mem_nil,
            false_implies,implies_true,and_true] at test
          rw [e1,e1,e2,e2,e3,e3,e4,e4,test]
          constructor
          · rintro ⟨d,c,b',a'⟩
            exact ⟨bitsOf_injective _ a',bitsOf_injective _ b',bitsOf_injective _ c,bitsOf_injective _ d⟩
          · rintro ⟨rfl,rfl,rfl,rfl⟩
            exact ⟨rfl,rfl,rfl,rfl⟩

end TreeAdjoiningLanguages.VaryingComparisons
