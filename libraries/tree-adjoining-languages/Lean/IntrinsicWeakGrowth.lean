import CommutingBallBound

namespace TreeAdjoiningLanguages.IntrinsicWeakGrowth
open MullerSchupp.GroupComparisons MullerSchupp.GrammarDifferences TreeAdjoiningLanguages.ComparisonTableWords TreeAdjoiningLanguages.ComparisonBallPools
open MullerSchupp.ParentCosets (Subgroup)
open MullerSchupp.PathGrowth (Represents WordLength Span FinitelyGenerated)
open MullerSchupp.HeadSimulation (HeadRules)
variable {G T N : Type} [GroupLaw G] {ev : T → G} {h : HeadRules N T} {start : N}
local infixl:70 " ⋆ " => GroupLaw.mul
local prefix:max "ι" => GroupLaw.inv
local notation "𝟙" => GroupLaw.one

structure Alphabet (ev : T → G) extends Symmetric ev where
  letters : List T
  allLetters : ∀ t, t ∈ letters
  generates : ∀ g, ∃ w : List T, read ev w = g

def Alphabet.values (a : Alphabet ev) := a.letters.map ev

theorem Alphabet.symmetric (a : Alphabet ev) {g : G} (hg : g ∈ a.values) : ι g ∈ a.values := by
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp hg
  exact List.mem_map.mpr ⟨a.bar t,a.allLetters _,a.inverse _⟩

private theorem read_map (e : T → G) (w : List T) : wordProduct (w.map e) = read e w := by
  induction w with
  | nil => rfl
  | cons t w ih => exact congrArg (fun v => e t ⋆ v) ih

theorem Alphabet.represents (a : Alphabet ev) (g : G) : ∃ n, Represents a.values g n := by
  obtain ⟨w,eq⟩ := a.generates g
  exact ⟨w.length,w.map ev,by intro x hx; obtain ⟨t,_,rfl⟩ := List.mem_map.mp hx
                              exact List.mem_map.mpr ⟨t,a.allLetters _,rfl⟩,
    (read_map _ _).trans eq,by simp⟩

private theorem lift_word (a : Alphabet ev) (xs : List G) (valid : ∀ x ∈ xs, x ∈ a.values) :
    ∃ w : List T, w.map ev = xs := by
  induction xs with
  | nil => exact ⟨[],rfl⟩
  | cons x xs ih =>
    obtain ⟨t,_,id⟩ := List.mem_map.mp (valid x (by simp))
    obtain ⟨w,rfl⟩ := ih (fun g hg => valid g (List.mem_cons_of_mem _ hg))
    exact ⟨t::w,by simp [id]⟩

noncomputable def Alphabet.metric (a : Alphabet ev) :=
  WordLength.ofAlphabet a.values (fun _ hg => a.symmetric hg) a.represents

theorem Alphabet.in_ball (a : Alphabet ev) (g : G) (L : Nat) : (a.metric.len g ≤ L) ↔ InBall ev L g := by
  have spec := WordLength.ofAlphabet_shortest a.values (fun _ hx => a.symmetric hx) a.represents g
  constructor
  · intro bound
    obtain ⟨xs,mem,eval,len⟩ := spec.1
    obtain ⟨w,id⟩ := lift_word a xs mem
    have lenMap : w.length = xs.length := by simpa using congrArg List.length id
    exact ⟨w,by rw [← read_map,id,eval],Nat.le_trans (Nat.le_of_eq (lenMap.trans len)) bound⟩
  · rintro ⟨w,eval,short⟩
    refine Nat.le_trans (spec.2 w.length ⟨w.map ev,?_,(read_map _ _).trans eval,by simp⟩) short
    intro x hx
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hx
    exact List.mem_map.mpr ⟨t,a.allLetters _,rfl⟩

def SmallAt (p : G → Prop) (metric : WordLength G) (D d R : Nat) :=
  ∀ xs : List G, xs.Nodup → (∀ x ∈ xs, p x ∧ metric.len x ≤ R) → xs.length ≤ D*(R+1)^d

def Cofinal (P : Nat → Prop) := ∀ L, ∃ R ≥ L, P R

theorem one_cofinal {U V : Nat → Prop} (all : ∀ r, U r ∨ V r) : Cofinal U ∨ Cofinal V := by
  classical
  by_cases first : Cofinal U
  · exact Or.inl first
  · apply Or.inr
    have cutoff : ∃ L, ∀ r ≥ L, ¬ U r := by
      apply Classical.byContradiction; intro no
      apply first; intro L
      apply Classical.byContradiction; intro blocked
      exact no ⟨L,fun r hr yes => blocked ⟨r,hr,yes⟩⟩
    obtain ⟨L,cutoff⟩ := cutoff
    intro n
    exact ⟨max L n,Nat.le_max_right _ _,(all _).resolve_left (cutoff _ (Nat.le_max_left _ _))⟩

theorem small_side (a : Alphabet ev) (wp : WordProblem ev h start) (names : List N)
    (allNames : ∀ A, A ∈ names) :
    ∃ D d, ∀ (H K : Subgroup G), (∀ x, H.mem x → ∀ y, K.mem y → x ⋆ y = y ⋆ x) →
      Cofinal (SmallAt H.mem a.metric D d) ∨ Cofinal (SmallAt K.mem a.metric D d) := by
  obtain ⟨D,d,bound⟩ := TreeAdjoiningLanguages.CommutingBallBound.uniform_polynomial a.toSymmetric wp names allNames
  refine ⟨D,d,?_⟩
  intro H K commute
  apply one_cofinal
  intro L
  by_cases left : SmallAt H.mem a.metric D d L
  · exact Or.inl left
  · apply Or.inr
    intro ys ny hy
    apply Classical.byContradiction; intro largeK
    apply left
    intro xs nx hx
    have b := bound H K commute L xs ys nx ny
      (fun x h => ⟨(hx x h).1,(a.in_ball x L).mp (hx x h).2⟩)
      (fun y h => ⟨(hy y h).1,(a.in_ball y L).mp (hy y h).2⟩)
    omega

private theorem sq_vs_exp (q : Nat) (big : 5 ≤ q) : q*q < 2^q := by
  obtain ⟨k,rfl⟩ : ∃ k, q = 5+k := ⟨q-5,by omega⟩
  clear big
  induction k with
  | zero => decide
  | succ k ih =>
    let n := 5+k
    change n*n < 2^n at ih
    change (n+1)*(n+1) < 2^(n+1)
    have bound := Nat.mul_le_mul_right n (show 3 ≤ n by dsimp [n]; omega)
    rw [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one,Nat.pow_succ]
    omega

/-- The bound of the finite conjugation graph beats every polynomial at
all sufficiently large radii, as needed for a cofinal sequence. -/
theorem growth_beats_polynomial (C D d : Nat) (hc : 0 < C) :
    ∃ R₀, ∀ R ≥ R₀, D*(R+1)^d < 2 ^ (Nat.sqrt (R/C)-1) := by
  let A := D+(C+2)*d+4
  let B := 2*d
  let q₀ := A+B+5
  refine ⟨(2^q₀ * 2^q₀)*C,?_⟩
  intro R threshold
  let s := Nat.sqrt (R/C)
  let q := (s+1).log2
  have low : 2^q₀ * 2^q₀ ≤ R/C := (Nat.le_div_iff_mul_le hc).mpr threshold
  have upper : R/C < (s+1)*(s+1) := Nat.lt_succ_sqrt _
  have qmin : q₀ ≤ q := (Nat.le_log2 (by omega : s+1 ≠ 0)).mpr
    (Nat.mul_self_le_mul_self_iff.mp (Nat.le_of_lt (Nat.lt_of_le_of_lt low upper)))
  have rad : R+1 ≤ (s+1)*(s+1)*C := (Nat.div_lt_iff_lt_mul hc).mp upper
  have top : s+1 ≤ 2^(q+1) := Nat.le_of_lt Nat.lt_log2_self
  have cap := Nat.mul_le_mul (Nat.mul_le_mul top top) (Nat.le_of_lt (Nat.lt_two_pow_self (n:=C)))
  rw [← Nat.pow_add,← Nat.pow_add] at cap
  have poly := Nat.mul_le_mul (Nat.le_of_lt (Nat.lt_two_pow_self (n:=D)))
    (Nat.pow_le_pow_left (Nat.le_trans rad cap) d)
  rw [← Nat.pow_mul,← Nat.pow_add] at poly
  apply Nat.lt_of_le_of_lt poly
  apply (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mpr
  have expansion : D + (q+1+(q+1)+C)*d + 4 = A+B*q := by
    have twice : (2*d)*q = q*d+q*d := by rw [Nat.mul_assoc,Nat.mul_comm d q,Nat.two_mul]
    unfold A B
    rw [twice]
    simp only [Nat.add_mul,Nat.one_mul,Nat.two_mul]
    omega
  have factor := Nat.mul_le_mul_right q (show B+1 ≤ q by dsimp [q₀] at qmin; omega)
  rw [Nat.succ_mul] at factor
  have aa : A ≤ q := by dsimp [q₀] at qmin; omega
  have sq := sq_vs_exp q (by dsimp [q₀] at qmin; omega)
  have below : 2^q ≤ s+1 := Nat.log2_self_le (by omega)
  omega

theorem finitely_generated_of_small {P : G → Prop} {w : WordLength G} {D d : Nat}
    (small : Cofinal (SmallAt P w D d))
    (growth : ¬ FinitelyGenerated P →
      ∃ C > 0, ∀ r ≥ C, ∃ xs : List G, xs.Nodup ∧ 2^(Nat.sqrt (r/C)-1) ≤ xs.length ∧
        ∀ x ∈ xs, P x ∧ w.len x ≤ r) : FinitelyGenerated P := by
  apply Classical.byContradiction; intro nf
  obtain ⟨C,hc,big⟩ := growth nf
  obtain ⟨R₀,beats⟩ := growth_beats_polynomial C D d hc
  obtain ⟨R,limit,upper⟩ := small (max R₀ C)
  obtain ⟨xs,nd,lower,members⟩ := big R (Nat.le_trans (Nat.le_max_right _ _) limit)
  have high := beats R (Nat.le_trans (Nat.le_max_left _ _) limit)
  have low := upper xs nd members
  omega

def signed (gens : List G) := gens ++ gens.map GroupLaw.inv

def IntrinsicBall (gens : List G) (r : Nat) (x : G) :=
  ∃ n ≤ r, Represents (signed gens) x n

/-- Hypotheses for the weak-polynomial-growth theorem. The subgroup is
specified extensionally, and an intrinsic ball consists of products of
at most r letters in the generators and their inverses. -/
def WeakIntrinsic (P : G → Prop) : Prop :=
  ∃ gens : List G, (∀ x, P x ↔ Span gens x) ∧ ∃ D d, Cofinal fun r =>
    ∀ xs : List G, xs.Nodup → (∀ x ∈ xs, IntrinsicBall gens r x) → xs.length ≤ D*(r+1)^d

private theorem le_list_sum {xs : List Nat} {x : Nat} (h : x ∈ xs) : x ≤ xs.sum := by
  induction xs with
  | nil => simp at h
  | cons a t ih =>
    rcases List.mem_cons.mp h with rfl|ht
    · simp
    · exact Nat.le_trans (ih ht) (by simp)

private theorem word_size {w : WordLength G} (xs : List G) (E : Nat) (short : ∀ x ∈ xs, w.len x ≤ E) :
    w.len (wordProduct xs) ≤ xs.length*E := by
  induction xs with
  | nil => simp [wordProduct,w.unit]
  | cons x xs ih =>
    have top := w.mult x (wordProduct xs)
    have left := short x (by simp)
    have right := ih (fun y hy => short _ (List.mem_cons_of_mem _ hy))
    simp only [wordProduct,List.length_cons,Nat.succ_mul]
    omega

private theorem word_span (gens xs : List G) (inside : ∀ x ∈ xs, x ∈ signed gens) : Span gens (wordProduct xs) := by
  induction xs with
  | nil => exact .unit
  | cons x xs ih =>
    apply Span.mult _ (ih (fun y hy => inside _ (List.mem_cons_of_mem _ hy)))
    rcases List.mem_append.mp (inside x (by simp)) with h|h
    · exact .gen h
    · obtain ⟨g,hg,rfl⟩ := List.mem_map.mp h
      exact .inv (.gen hg)

theorem intrinsic_of_cofinal {w : WordLength G} {P : G → Prop} {D d : Nat}
    (fg : FinitelyGenerated P) (small : Cofinal (SmallAt P w D d)) : WeakIntrinsic P := by
  obtain ⟨gens,spans⟩ := fg
  let E := (gens.map w.len).sum+1
  have positive : 0 < E := by dsimp [E]; omega
  have bounded (g : G) (hg : g ∈ gens) : w.len g ≤ E :=
    Nat.le_trans (le_list_sum (List.mem_map.mpr ⟨g,hg,rfl⟩)) (by dsimp [E]; omega)
  have signedBound (g : G) (hg : g ∈ signed gens) : w.len g ≤ E := by
    rcases List.mem_append.mp hg with h|h
    · exact bounded _ h
    · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
      rw [w.inverse]
      exact bounded _ hz
  refine ⟨gens,spans,D*E^d,d,?_⟩
  intro L
  obtain ⟨R,hr,ball⟩ := small (L*E)
  let r := R/E
  have rLarge : L ≤ r := (Nat.le_div_iff_mul_le positive).mpr hr
  have cap : R+1 ≤ (r+1)*E := (Nat.div_lt_iff_lt_mul positive).mp (Nat.lt_succ_self _)
  refine ⟨r,rLarge,?_⟩
  intro xs nd within
  have bound := ball xs nd (by
    intro x hx
    obtain ⟨n,hn,letters,hletters,rfl,rfl⟩ := within x hx
    refine ⟨(spans _).mpr (word_span gens letters hletters),?_⟩
    exact Nat.le_trans (word_size letters E (fun z hz => signedBound _ (hletters z hz)))
      ((Nat.le_div_iff_mul_le positive).mp hn))
  apply Nat.le_trans bound
  have poly := Nat.mul_le_mul_left D (Nat.pow_le_pow_left cap d)
  rwa [Nat.mul_pow,Nat.mul_comm ((r+1)^d),← Nat.mul_assoc] at poly

end TreeAdjoiningLanguages.IntrinsicWeakGrowth
