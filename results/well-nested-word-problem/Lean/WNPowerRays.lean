import WNGroupExponents
import ParentCosets

/-! A cofinal family of solutions of a word in independent powers gives
an equal-exponent identity, with the same number of syllables and with
separation of consecutive directions preserved under the change of bases. -/
namespace WellNestedWordProblem.PowerRays
open scoped Pointwise

theorem positive_ray {I : Type} [Fintype I] {S : Set (I → Nat)} (sl : IsSemilinearSet S)
    (cofinal : ∀ N : Nat, ∃ x ∈ S, ∀ i, N < x i) :
    ∃ b e : I → Nat, (∀ i, 0 < e i) ∧ ∀ t : Nat, (fun i => b i + t * e i) ∈ S := by
  classical
  obtain ⟨parts,fin,pieces,rfl⟩ := sl
  let _ := fin.fintype
  have charts (s : parts) := pieces s.val s.property
  choose b gens _ hg using charts
  let cap (s : parts) := Finset.univ.sup (b s)
  obtain ⟨x,⟨s,hs,hx⟩,high⟩ := cofinal (Finset.univ.sup cap)
  let j : parts := ⟨s,hs⟩
  have hx' : x ∈ b j +ᵥ (AddSubmonoid.closure (gens j) : Set (I → Nat)) := (hg j) ▸ hx
  obtain ⟨e,he,rfl⟩ := Set.mem_vadd_set.mp hx'
  refine ⟨b j,e,fun i => ?_,fun t => Set.mem_sUnion_of_mem (t := s) ?_ hs⟩
  · have low := (Finset.le_sup (f := b j) (Finset.mem_univ i)).trans
        (Finset.le_sup (f := cap) (Finset.mem_univ j))
    have large : Finset.univ.sup cap < b j i + e i := high i
    omega
  · rw [show s = _ from hg j]
    exact Set.vadd_mem_vadd_set (AddSubmonoid.nsmul_mem _ he t)

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.GrammarDifferences (read read_append)
open MullerSchupp.ParentCosets (Related InfiniteOrder pow conj)
variable {G I T : Type} [GroupLaw G]
local infixl:70 " ⋆ " => GroupLaw.mul
local notation "𝟙" => GroupLaw.one

def product (a : I → G) (x : I → Nat) (w : List I) := read (fun i => pow (a i) (x i)) w

def shifted (a : I → G) (b e : I → Nat) (start : G) : List I → List G
  | [] => []
  | i::w => conj start (pow (a i) (e i)) :: shifted a b e (start ⋆ pow (a i) (b i)) w

theorem equal_at (a : I → G) (b e : I → Nat) (t : Nat) (w : List I) (x : G) :
    x ⋆ product a (fun i => b i + t * e i) w =
      read (fun g => pow g t) (shifted a b e x w) ⋆ (x ⋆ product a b w) := by
  induction w generalizing x with
  | nil => simp [product,shifted,MullerSchupp.GrammarDifferences.read]
  | cons i w ih =>
    simp only [product,MullerSchupp.GrammarDifferences.read,shifted] at ih ⊢
    rw [Nat.add_comm (b i),Nat.mul_comm t,MullerSchupp.ParentCosets.pow_add,← MullerSchupp.ParentCosets.pow_mul,
      ← MullerSchupp.ParentCosets.conj_pow]
    simp only [conj,GroupLaw.assoc]
    have tailEq := ih (x ⋆ pow (a i) (b i))
    simp only [GroupLaw.assoc] at tailEq
    have h := congrArg (fun v => (x ⋆ pow (pow (a i) (e i)) t ⋆ GroupLaw.inv x) ⋆ v) tailEq
    simpa only [GroupLaw.assoc,MullerSchupp.PathGrowth.inv_left] using h

theorem related_power (a : G) {e : Nat} (pos : 0<e) : Related (pow a e) a :=
  ⟨1,e,by decide,pos,Or.inl (MullerSchupp.ParentCosets.pow_one _)⟩

private theorem untransport (x : G) {a b : G} (h : Related (conj x a) (conj x b)) : Related a b := by
  have back := MullerSchupp.ParentCosets.related_conj (GroupLaw.inv x) h
  simpa only [←MullerSchupp.ParentCosets.conj_comp,GroupLaw.inv_mul,MullerSchupp.ParentCosets.one_conj] using back

private theorem pow_fixes (a : G) (b : Nat) : conj (pow a b) a = a := by
  simp only [conj,← MullerSchupp.ParentCosets.pow_commutes,GroupLaw.assoc,GroupLaw.mul_inv,GroupLaw.mul_one]

def separated : List G → Prop
  | [] | [_] => True
  | a::b::w => ¬Related a b ∧ separated (b::w)

theorem separated_shifted (a : I → G) (b e : I → Nat) (ep : ∀ i, 0<e i) (w : List I) (x : G)
    (s : separated (w.map a)) : separated (shifted a b e x w) := by
  induction w generalizing x with
  | nil => trivial
  | cons i w ih =>
    cases w with
    | nil => trivial
    | cons j w =>
      obtain ⟨diff,rest⟩ := s
      refine ⟨fun h => diff ?_,ih _ rest⟩
      change Related (conj x (pow (a i) (e i))) (conj (x ⋆ pow (a i) (b i)) (pow (a j) (e j))) at h
      rw [MullerSchupp.ParentCosets.conj_comp] at h
      have h' := MullerSchupp.ParentCosets.related_trans (MullerSchupp.ParentCosets.related_symm (related_power (a i) (ep i)))
        (MullerSchupp.ParentCosets.related_trans (untransport x h)
          (MullerSchupp.ParentCosets.related_conj _ (related_power (a j) (ep j))))
      apply untransport (pow (a i) (b i))
      rw [pow_fixes]
      exact h'

private theorem repeat_value (v : I → G) (i : I) (n : Nat) : read v (List.replicate n i)=pow (v i) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,MullerSchupp.GrammarDifferences.read,ih,pow,MullerSchupp.ParentCosets.pow_commutes]

private theorem blocks_value (a : Fin n → G) (x : Fin n → Nat) :
    read a (WellNestedWordProblem.BoundedSlices.blocks x) = product a x (List.finRange n) := by
  unfold WellNestedWordProblem.BoundedSlices.blocks
  generalize List.finRange n = w
  induction w with
  | nil => rfl
  | cons i w ih => simp [List.flatMap_cons,read_append,repeat_value,product,MullerSchupp.GrammarDifferences.read,ih]

theorem equal_power_reduction {ev : T → G} (m : TreeAdjoiningLanguages.MonoidWordMarking.Marking ev)
    (wp : WellNestedMCFG.IsWellNestedMCFL {w | read ev w = 𝟙}) (a : Fin n → G)
    (s : separated ((List.finRange n).map a)) (inf : ∀ i, InfiniteOrder (a i))
    (cofinal : ∀ N : Nat, ∃ x : Fin n → Nat, product a x (List.finRange n)=𝟙 ∧ ∀ i, N<x i) :
    ∃ w : List G, w.length = n ∧ separated w ∧ (∀ g∈w, InfiniteOrder g) ∧
      ∀ t, read (fun g => pow g t) w=𝟙 := by
  have sem := WellNestedWordProblem.BoundedSlices.word_problem_exponents m wp a
  simp_rw [blocks_value] at sem
  obtain ⟨b,e,pos,ray⟩ := positive_ray sem cofinal
  have base : product a b (List.finRange n) = 𝟙 := by simpa using ray 0
  let w := shifted a b e 𝟙 (List.finRange n)
  have len (l : List (Fin n)) (p : G) : (shifted a b e p l).length=l.length := by
    induction l generalizing p with
    | nil => rfl
    | cons i l ih => simp only [shifted,List.length_cons,ih]
  have live (l : List (Fin n)) (p : G) : ∀ g∈shifted a b e p l, InfiniteOrder g := by
    induction l generalizing p with
    | nil => simp [shifted]
    | cons i l ih =>
      intro g hg
      rcases List.mem_cons.mp hg with rfl|hm
      · apply MullerSchupp.ParentCosets.infinite_conj
        intro k hk
        rw [MullerSchupp.ParentCosets.pow_mul]
        exact inf i _ (Nat.mul_pos (pos i) hk)
      · exact ih _ _ hm
  refine ⟨w,by simp [w,len],separated_shifted _ _ _ pos _ _ s,live _ _,fun t => ?_⟩
  have h := equal_at a b e t (List.finRange n) 𝟙
  have rt : product a (fun i => b i + t*e i) (List.finRange n)=𝟙 := ray t
  simpa [rt,base,w] using h.symm

#print axioms equal_power_reduction
end WellNestedWordProblem.PowerRays
