import DifferenceWeakGrowth

namespace TreeAdjoiningLanguages.OrdinaryDifferenceGrowth
open MullerSchupp.GroupComparisons MullerSchupp.GrammarDifferences TreeAdjoiningLanguages.IntrinsicWeakGrowth TreeAdjoiningLanguages.DifferenceWeakGrowth TreeAdjoiningLanguages.HeadFrames MullerSchupp.ParentCosets
open MullerSchupp.HeadSimulation (HeadRules)
open MullerSchupp.PathGrowth (FinitelyGenerated Span WordLength)
variable {G N T : Type} [GroupLaw G] {ev : T → G} {h : HeadRules N T} {start : N}
local infixl:70 " ⋆ " => GroupLaw.mul
local prefix:max "ι" => GroupLaw.inv

/-- The full sequence of intrinsic balls, with the same generating set,
coefficient, and degree at every radius. -/
def OrdinaryGrowth (P : G → Prop) :=
  ∃ gens : List G, (∀ a, P a ↔ Span gens a) ∧ ∃ D d, ∀ r,
    ∃ ball : List G, ball.Nodup ∧ (∀ a, a ∈ ball ↔ IntrinsicBall gens r a) ∧
      ball.length ≤ D*(r+1)^d

theorem uniform_other {P V : G → Prop} {metric : WordLength G} {D d : Nat}
    (either : ∀ r, SmallAt P metric D d r ∨ SmallAt V metric D d r)
    (notOften : ¬ Cofinal (SmallAt P metric D d)) :
    ∃ D', ∀ r, SmallAt V metric D' d r := by
  classical
  obtain ⟨k,stop⟩ : ∃ k, ∀ r ≥ k, ¬ SmallAt P metric D d r := by
    simpa [Cofinal] using notOften
  refine ⟨D*(k+1)^d,?_⟩
  intro r xs nd mem
  let R := max r k
  have hr : r ≤ R := Nat.le_max_left _ _
  have hk : k ≤ R := Nat.le_max_right _ _
  have bound := ((either R).resolve_left (stop R hk)) xs nd
    (fun a ha => ⟨(mem a ha).1,Nat.le_trans (mem a ha).2 hr⟩)
  have cap : R+1 ≤ (k+1)*(r+1) := by
    have x : r+1 ≤ (k+1)*(r+1) := by simpa using Nat.mul_le_mul_right (r+1) (show 1≤k+1 by omega)
    have y : k+1 ≤ (k+1)*(r+1) := by simpa using Nat.mul_le_mul_left (k+1) (show 1≤r+1 by omega)
    dsimp [R]; omega
  have grow := Nat.mul_le_mul_left D (Nat.pow_le_pow_left cap d)
  rw [Nat.mul_pow,← Nat.mul_assoc] at grow
  exact Nat.le_trans bound grow

private theorem word_metrics (w : WordLength G) (xs : List G) (E : Nat)
    (bounded : ∀ g ∈ xs, w.len g ≤ E) : w.len (wordProduct xs) ≤ xs.length*E := by
  induction xs with
  | nil => simp [wordProduct,w.unit]
  | cons a xs ih =>
    have top := w.mult a (wordProduct xs)
    have one := bounded a (by simp)
    have tail := ih (fun g hg => bounded _ (List.mem_cons_of_mem _ hg))
    simp only [wordProduct,List.length_cons,Nat.succ_mul]; omega

theorem intrinsic_all {P : G → Prop} {w : WordLength G} {D d : Nat}
    (fg : FinitelyGenerated P) (small : ∀ r, SmallAt P w D d r) : OrdinaryGrowth P := by
  obtain ⟨gens,spans⟩ := fg
  let E := (signed gens).map w.len |>.sum
  have leSum {l : List Nat} {k : Nat} (hk : k ∈ l) : k ≤ l.sum := by
    induction l with
    | nil => simp at hk
    | cons a l ih => rcases List.mem_cons.mp hk with rfl | h <;> simp_all <;> omega
  have within (a : G) (ha : a ∈ signed gens) : w.len a ≤ E :=
    leSum (List.mem_map.mpr ⟨a,ha,rfl⟩)
  have span {l : List G} (ok : ∀ a ∈ l, a ∈ signed gens) : Span gens (wordProduct l) := by
    induction l with
    | nil => exact .unit
    | cons a l ih =>
      apply Span.mult _ (ih (fun b hb => ok _ (List.mem_cons_of_mem _ hb)))
      rcases List.mem_append.mp (ok a (by simp)) with left | right
      · exact .gen left
      · obtain ⟨g,hg,rfl⟩ := List.mem_map.mp right; exact .inv (.gen hg)
  refine ⟨gens,spans,D*(E+1)^d,d,?_⟩
  intro r
  obtain ⟨xs,nd,all⟩ := finite_intrinsic_ball gens r
  refine ⟨xs,nd,all,?_⟩
  have b := small (r*E) xs nd (by
    intro g hg
    obtain ⟨n,hn,l,letters,rfl,rfl⟩ := (all g).mp hg
    exact ⟨(spans _).mpr (span letters),Nat.le_trans (word_metrics w _ E (fun a ha => within a (letters a ha)))
      (Nat.mul_le_mul_right _ hn)⟩)
  have cap : r*E+1 ≤ (E+1)*(r+1) := by rw [Nat.add_mul,Nat.mul_add,Nat.mul_comm E r]; omega
  have grow := Nat.mul_le_mul_left D (Nat.pow_le_pow_left cap d)
  rw [Nat.mul_pow,← Nat.mul_assoc] at grow
  exact Nat.le_trans b grow

theorem nonfg_side [DecidableEq N] (a : Alphabet ev) (wp : WordProblem ev h start)
    (base : Bases h start) (book : FiniteRules h) (names : List N) (allNames : ∀ A, A ∈ names) (A : N) :
    (¬ FinitelyGenerated (H ev base A) → OrdinaryGrowth (K ev base A)) ∧
    (¬ FinitelyGenerated (K ev base A) → OrdinaryGrowth (H ev base A)) := by
  classical
  obtain ⟨D,d,bound⟩ := TreeAdjoiningLanguages.CommutingBallBound.uniform_polynomial a.toSymmetric wp names allNames
  have either (r : Nat) : SmallAt (H ev base A) a.metric D d r ∨ SmallAt (K ev base A) a.metric D d r := by
    by_cases left : SmallAt (H ev base A) a.metric D d r
    · exact Or.inl left
    apply Or.inr; intro ys ny hy
    apply Classical.byContradiction; intro tooBig; apply left; intro xs nx hx
    have b := bound (HG ev base A) (KG ev base A) (fun _ u _ v => difference_groups_commute ev base wp.sound u v)
      r xs ys nx ny
      (fun x mem => ⟨(hx x mem).1,(a.in_ball _ _).mp (hx x mem).2⟩)
      (fun x mem => ⟨(hy x mem).1,(a.in_ball _ _).mp (hy x mem).2⟩)
    omega
  have force {P : G → Prop} (which : P=H ev base A ∨ P=K ev base A) {D' : Nat}
      (cof : Cofinal (SmallAt P a.metric D' d)) : FinitelyGenerated P := by
    exact finitely_generated_of_small cof
      (difference_growth ev base book wp.sound names allNames a.values (fun _ hx => a.symmetric hx) a.represents A P which)
  constructor
  · intro nf
    obtain ⟨D',all⟩ := uniform_other either (fun oft => nf (force (.inl rfl) oft))
    exact intrinsic_all (force (.inr rfl) (fun L => ⟨L,Nat.le_refl _,all L⟩)) all
  · intro nf
    obtain ⟨D',all⟩ := uniform_other (fun r => (either r).symm) (fun oft => nf (force (.inr rfl) oft))
    exact intrinsic_all (force (.inl rfl) (fun L => ⟨L,Nat.le_refl _,all L⟩)) all

end TreeAdjoiningLanguages.OrdinaryDifferenceGrowth
