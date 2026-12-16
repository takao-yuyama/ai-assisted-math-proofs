import WNPlaneSyllableEncoding

/-! A grammar-only constant bounds the total unpumped part by the
number of syllables, with no bound on that number. -/
namespace WNPlane.SyllableTags
open WellNestedMCFG SyllableTrace SyllableRule SyllableParser SyllableSpans
variable {A : Type}

def blocks {m : ℕ} (s : Fin m→A) (x : Fin m→ℕ) := (copies (List.finRange m) x).map s

private theorem recover {m : ℕ} (s : Fin m→A) {w : List (Tag A m)} {lo hi : ℕ}
    (h : word edge w=.interval lo hi) : w.map (project s)=blocks s (fun j => (ids w).count j) := by
  obtain ⟨order,_,eq,_⟩ := readable s h
  exact eq.trans (congrArg (List.map s) (canonical (ids w) order))

private theorem count_length {m : ℕ} (us : List (Fin m)) : ∑j:Fin m,us.count j=us.length := by
  induction us with
  | nil => simp
  | cons a l ih =>
    have eq (j : Fin m) : (a::l).count j=l.count j + if a=j then 1 else 0 := by
      by_cases e : a=j <;> simp [e]
    simp only [eq,Finset.sum_add_distrib,ih]
    simp

theorem syllable_pumping [Finite A] {L : Language A} (wn : IsWellNestedMCFL L) :
    ∃C:ℕ,0<C ∧ ∀ (m:ℕ) (_pos:0<m) (s : Fin m→A) (x : Fin m→ℕ) (_live : ∀i,0<x i)
      (_accepted : blocks s x∈L),∃ y:Fin m→ℕ,(∀j,y j≤x j) ∧ (∑j,y j)≤C*m ∧
      blocks s y∈L ∧ ∀n:ℕ,blocks s (fun j => x j+n*(x j-y j))∈L := by
  classical
  obtain ⟨N,G,gw,rfl⟩ := wn
  obtain ⟨C,shrink⟩ := compressed_words (M:=ℕ→ℕ) G gw
  refine ⟨2*C+1,by omega,?_⟩
  intro m pos s x live accepted
  let w : List (Tag A m) := encoding x
  have root : word edge w=.interval 0 m := encoding_word _ pos
  have cnt (j : Fin m) : (ids w).count j=x j := by simp [w,encoding_ids x live,count_copies,List.count_finRange]
  have proj : w.map (project s)=blocks s x := by simpa only [cnt] using recover s root
  have eq := lift_language G gw (project s) Sum.inl (fun _ => rfl)
  have lang : w∈(liftGrammar G (project s)).language := by rw [eq]; change w.map (project s)∈G.language; rw [proj]; exact accepted
  obtain ⟨u,hu,ru,lu,v,split,pump⟩ := shrink (Tag A m) (project s) edge edge_good charge w lang (by rw [root]; exact Trace.noConfusion)
  let y (j : Fin m) := (ids u).count j
  have yr := ru.trans root
  have yp := recover s yr
  have add (j : Fin m) : x j=y j+v.2 j.val := by
    have h := congrArg (fun a : ℕ×(ℕ→ℕ) => a.2 j.val) split
    change (WellNestedWordProblem.MCFG.value (charges (weighted charge) edge) w).2 j.val=
      (WellNestedWordProblem.MCFG.value (charges (weighted charge) edge) u).2 j.val + v.2 j.val at h
    simpa only [counts,cnt,y] using h
  have small : (∑j,y j)≤(2*C+1)*m := by
    rw [show (∑j,y j)=(ids u).length from count_length _,
      (readable s yr).2.2.2]
    rw [root] at lu
    have size : u.length≤C*(m+1) := by simpa [weight,mark] using lu
    have cw : C≤C*m := Nat.le_mul_of_pos_right C pos
    rw [Nat.mul_add,Nat.mul_one] at size
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc]
    omega
  refine ⟨y,fun j => by have := add j; omega,small,?_,?_⟩
  · rw [eq] at hu; change u.map (project s)∈G.language at hu
    exact yp ▸ hu
  · intro n
    obtain ⟨z,hz,rz,hv⟩ := pump n
    have ct (j : Fin m) : (ids z).count j=x j+n*(x j-y j) := by
      have h := congrArg (fun a : ℕ×(ℕ→ℕ) => a.2 j.val) hv
      change (WellNestedWordProblem.MCFG.value (charges (weighted charge) edge) z).2 j.val=
        (WellNestedWordProblem.MCFG.value (charges (weighted charge) edge) w).2 j.val+n • v.2 j.val at h
      rw [counts,counts,cnt,show v.2 j.val=x j-y j by have := add j; omega] at h
      simpa using h
    have zp := recover s (rz.trans root)
    simp only [ct] at zp
    rw [eq] at hz
    exact zp ▸ (show z.map (project s)∈G.language from hz)

#print axioms syllable_pumping
end WNPlane.SyllableTags
