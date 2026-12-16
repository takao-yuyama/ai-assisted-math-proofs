import IntrinsicWeakGrowth
import HeadFrames

namespace TreeAdjoiningLanguages.DifferenceWeakGrowth
open MullerSchupp.GroupComparisons MullerSchupp.GrammarDifferences TreeAdjoiningLanguages.IntrinsicWeakGrowth TreeAdjoiningLanguages.HeadFrames
open MullerSchupp.HeadSimulation (HeadRules)
open MullerSchupp.PathGrowth (Span)
variable {G T N : Type} [GroupLaw G] {ev : T → G} {h : HeadRules N T} {start : N}
local infixl:70 " ⋆ " => GroupLaw.mul
local notation "𝟙" => GroupLaw.one

/-- For each actual head symbol, one of the actual two difference subgroups
meets the intrinsic weak-growth hypotheses. -/
theorem weak_intrinsic_side [DecidableEq N] (a : Alphabet ev) (wp : WordProblem ev h start)
    (base : Bases h start) (book : FiniteRules h) (names : List N) (allNames : ∀ A, A ∈ names) (A : N) :
    WeakIntrinsic (H ev base A) ∨ WeakIntrinsic (K ev base A) := by
  obtain ⟨D,d,small⟩ := small_side a wp names allNames
  have either := small (HG ev base A) (KG ev base A) (fun _ hx _ hy => difference_groups_commute ev base wp.sound hx hy)
  have weak (P : G → Prop) (which : P = H ev base A ∨ P = K ev base A)
      (cof : Cofinal (SmallAt P a.metric D d)) : WeakIntrinsic P := by
    apply intrinsic_of_cofinal _ cof
    apply finitely_generated_of_small cof
    exact difference_growth ev base book wp.sound names allNames a.values (fun _ hx => a.symmetric hx) a.represents A P which
  rcases either with left|right
  · exact Or.inl (weak _ (Or.inl rfl) left)
  · exact Or.inr (weak _ (Or.inr rfl) right)

private def words (S : List G) : Nat → List (List G)
  | 0 => [[]]
  | n+1 => [] :: S.flatMap (fun x => (words S n).map (x :: ·))

omit [GroupLaw G] in
private theorem words_exact (S : List G) (w : List G) (r : Nat) :
    w ∈ words S r ↔ w.length ≤ r ∧ ∀ g ∈ w, g ∈ S := by
  induction r generalizing w with
  | zero => cases w <;> simp [words]
  | succ n ih =>
    cases w with
    | nil => simp [words]
    | cons a w =>
      simp [words,ih,Nat.succ_le_succ_iff,and_comm]
      constructor
      · rintro ⟨_,ha,_,⟨rfl,rfl⟩,len,mem⟩
        exact ⟨len,ha,mem⟩
      · rintro ⟨len,ha,mem⟩
        exact ⟨a,ha,w,⟨rfl,rfl⟩,len,mem⟩

omit [GroupLaw G] in
private theorem unique_cover (xs : List G) : ∃ ys : List G, ys.Nodup ∧ ∀ x, x ∈ ys ↔ x ∈ xs := by
  classical
  induction xs with
  | nil => exact ⟨[],by simp,fun _ => Iff.rfl⟩
  | cons x xs ih =>
    obtain ⟨ys,nd,cover⟩ := ih
    by_cases h : x ∈ ys
    · exact ⟨ys,nd,by
        intro a; rw [List.mem_cons,← cover]; constructor
        · exact Or.inr
        · rintro (rfl|h') <;> assumption⟩
    · exact ⟨x :: ys,List.nodup_cons.mpr ⟨h,nd⟩,by simp [cover]⟩

theorem finite_intrinsic_ball (gens : List G) (r : Nat) :
    ∃ xs : List G, xs.Nodup ∧ ∀ g, g ∈ xs ↔ IntrinsicBall gens r g := by
  obtain ⟨xs,nd,cover⟩ := unique_cover ((words (signed gens) r).map wordProduct)
  refine ⟨xs,nd,?_⟩
  intro g
  rw [cover,List.mem_map]
  constructor
  · rintro ⟨w,hw,rfl⟩
    obtain ⟨size,letters⟩ := (words_exact _ _ _).mp hw
    exact ⟨w.length,size,w,letters,rfl,rfl⟩
  · rintro ⟨n,nr,w,inside,rfl,rfl⟩
    exact ⟨w,(words_exact _ _ _).mpr ⟨nr,inside⟩,rfl⟩

/-- A direct enumeration form of the hypothesis in Kleiner's
weak-polynomial-growth theorem. Every element of the intrinsic ball occurs
exactly once in the displayed polynomially bounded list. -/
def KleinerHypothesis (P : G → Prop) : Prop :=
  ∃ gens : List G, (∀ g, P g ↔ Span gens g) ∧ ∃ D d, Cofinal fun r =>
    ∃ ball : List G, ball.Nodup ∧ (∀ x, x ∈ ball ↔ IntrinsicBall gens r x) ∧ ball.length ≤ D*(r+1)^d

theorem kleiner_hypothesis {P : G → Prop} (weak : WeakIntrinsic P) : KleinerHypothesis P := by
  obtain ⟨gens,spans,D,d,cof⟩ := weak
  refine ⟨gens,spans,D,d,?_⟩
  intro L
  obtain ⟨r,hr,bound⟩ := cof L
  obtain ⟨ball,nd,full⟩ := finite_intrinsic_ball gens r
  exact ⟨r,hr,ball,nd,full,bound ball nd (fun x hx => (full x).mp hx)⟩

theorem kleiner_side [DecidableEq N] (a : Alphabet ev) (wp : WordProblem ev h start)
    (base : Bases h start) (book : FiniteRules h) (names : List N) (allNames : ∀ A, A ∈ names) (A : N) :
    KleinerHypothesis (H ev base A) ∨ KleinerHypothesis (K ev base A) :=
  (weak_intrinsic_side a wp base book names allNames A).imp kleiner_hypothesis kleiner_hypothesis

end TreeAdjoiningLanguages.DifferenceWeakGrowth
