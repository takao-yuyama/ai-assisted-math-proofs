import WNPlaneMinimumDirections
import WNPlaneSyllableDifferences

/-! The threshold for reduced relations is uniform in the number of
syllables. The set of allowed powers is closed under inversion and
positive powers. -/
namespace WNPlane.ShortCoset
open WellNestedMCFG SyllableTags
open MullerSchupp.GrammarDifferences (read)
open MullerSchupp.ParentCosets (Related InfiniteOrder conj)
attribute [local instance] WNPlane.projectInstance
variable {G A : Type} [Group G]

private theorem positive_rel (a : G) {n : ℕ} (pos : 0<n) : Related (a^n) a :=
  (natPow_project a n) ▸ WellNestedWordProblem.PowerRays.related_power a pos

private theorem active_power {a : G} (live : InfiniteOrder a) {n : ℕ} (pos : 0<n) : InfiniteOrder (a^n) := by
  intro t ht eq
  apply live (n*t) (Nat.mul_pos pos ht)
  rw [natPow_project, pow_mul,←natPow_project]; exact eq

private theorem relation_length {S : PowerAlphabet G} {w : List G} (rel : CyclicRelation S w)
    (live : ∀a∈w,InfiniteOrder a) : 3≤w.length := by
  match w with
  | [] => exact False.elim (rel.1 rfl)
  | [a] =>
    have unit : a=1 := by simpa using rel.2.2.2
    exfalso
    apply live a (by simp) 1 (by decide)
    rw [natPow_project,pow_one]; exact unit
  | [a,b] =>
    have unit : a=b⁻¹ := eq_inv_of_mul_eq_one_left (by simpa using rel.2.2.2)
    exact False.elim (rel.2.2.1.1 (by rw [unit]; exact inverse_line b))
  | a::b::c::l => simp

theorem uniform_relations [Finite A] (v : A→G) (live : ∀a,InfiniteOrder (v a))
    (grammar : IsWellNestedMCFL {w | read v w=1}) (no : ∀k,NoShortIdentity G k) :
    ∃B:ℕ,0<B ∧ ∀ S:PowerAlphabet G,
      (∀g∈S.letters,∃s:A,∃x:ℕ,B≤x ∧ g=v s^x) → ∀w,¬CyclicRelation S w := by
  classical
  obtain ⟨C,cpos,pumping⟩ := syllable_pumping grammar
  refine ⟨3*C+1,by omega,?_⟩
  intro S represents w rel
  let bad (k : ℕ) := ∃u:List G,CyclicRelation S u ∧ u.length=k
  have ex : ∃k,bad k := ⟨w.length,w,rel,rfl⟩
  obtain ⟨u,hu,ulen⟩ := Nat.find_spec ex
  have least (l : List G) (hl : CyclicRelation S l) : u.length≤l.length := ulen ▸ Nat.find_min' ex ⟨l,hl,rfl⟩
  choose s x large code using fun i : Fin u.length => represents u[i.val] (hu.2.1 _ (List.getElem_mem i.isLt))
  let a (i : Fin u.length) := v (s i)
  have positive (i : Fin u.length) : 0<x i := by have := large i; omega
  have full : (List.finRange u.length).map (fun j => a j^x j)=u := by
    apply List.ext_getElem
    · simp
    · intro i hi hj; simpa [a] using (code ⟨i,hj⟩).symm
  have all_live : ∀g∈u,InfiniteOrder g := by
    intro g hg; obtain ⟨i,hi,eq⟩ := List.getElem_of_mem hg
    rw [←eq,code ⟨i,hi⟩]; exact active_power (live _) (positive _)
  have len := relation_length hu all_live
  have accepted : blocks s x∈{w | read v w=1} := by
    change read v (blocks s x)=1
    rw [read_blocks]; change ((List.finRange u.length).map (fun j => a j^x j)).prod=1
    rw [full]; exact hu.2.2.2
  obtain ⟨y,sub,small,_,ray⟩ := pumping u.length (by omega) s x positive accepted
  let e (i : Fin u.length) := x i-y i
  let hat (i : Fin u.length) := max 1 (e i)
  let b := groupIncrement a x hat
  have hat_pos (i : Fin u.length) : 0<hat i := (Nat.zero_lt_one).trans_le (Nat.le_max_left 1 (e i))
  have power (i : Fin u.length) : (u.take i.val).prod=partialProduct (fun j => a j^x j) i.val := by
    have h := congrArg (fun l : List G => (l.take i.val).prod) full
    exact h.symm.trans (by simp [partialProduct])
  have line (i : Fin u.length) : Related (b i) (direction u i) := by
    unfold direction; rw [power,code i]
    apply MullerSchupp.ParentCosets.related_conj
    exact MullerSchupp.ParentCosets.related_trans (positive_rel (a i) (hat_pos i)) (MullerSchupp.ParentCosets.related_symm (positive_rel (a i) (positive i)))
  have opp : OppositeOnly b := fun i j ij r => minimum_directions S u hu least i j ij
    (MullerSchupp.ParentCosets.related_trans (MullerSchupp.ParentCosets.related_symm (line i)) (MullerSchupp.ParentCosets.related_trans r (line j)))
  have alive (i : Fin u.length) : InfiniteOrder (b i) := MullerSchupp.ParentCosets.infinite_conj _ (active_power (live (s i)) (hat_pos i))
  have eq (i : Fin u.length) (h : i∈active e) : b i=groupIncrement a x e i := by
    have h₁ : 0<e i := by simpa [active] using h
    simp [b,groupIncrement,hat,Nat.max_eq_right h₁]
  have active_eq : (active e).map b=(active e).map (groupIncrement a x e) := List.map_congr_left eq
  have idents : ∀n:ℕ,pure ((active e).map b) n=1 := by
    rw [active_eq]
    apply pumped_active
    · rw [full]; exact hu.2.2.2
    · intro n; have h := ray n; change read v (blocks s (fun j => x j+n*e j))=1 at h
      exact (read_blocks v s _).symm.trans h
  have order : (active e).Pairwise (·<·) := by
    apply List.Pairwise.filter
    apply List.pairwise_iff_getElem.mpr; intros; simpa
  have few := at_most_two b opp no _ order (fun i _ => alive i) idents
  exact (not_lt_of_ge few) (three_active len x y (fun i => by have := large i; omega) sub small)

#print axioms uniform_relations
end WNPlane.ShortCoset
