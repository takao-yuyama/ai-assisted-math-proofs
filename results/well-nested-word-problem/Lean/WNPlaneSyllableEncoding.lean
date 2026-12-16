import WNPlaneSyllableTags
import WNPlaneSyllableLanguage

/-! Encode each positive exponent by stay edges and one forward edge.
The weighted language records individual multiplicities of syllables. -/
namespace WNPlane.SyllableTags
open SyllableTrace SyllableRule SyllableParser SyllableSpans WellNestedMCFG
variable {A : Type} {m : ℕ}

def charge (s : Span) (j : ℕ) : ℕ := if s.1=j+1 then 1 else 0

theorem counts (w : List (Tag A m)) (j : Fin m) :
    (WellNestedWordProblem.MCFG.value (charges (weighted charge) edge) w).2 j.val=(ids w).count j := by
  induction w with
  | nil => rfl
  | cons t w ih =>
    change charge (mark (edge t)) j.val + (WellNestedWordProblem.MCFG.value (charges (weighted charge) edge) w).2 j.val=_
    rw [ih]
    cases t with
    | inl a => change 0 + (ids w).count j=(ids w).count j; omega
    | inr p =>
      obtain ⟨i,b⟩ := p
      by_cases eq : i=j
      · subst i; simp [ids,component,edge,charge,mark,Nat.add_comm]
      · have h : i.val≠j.val := fun e => eq (Fin.ext e)
        simp [ids,component,edge,charge,mark,h,eq]

def run (i : Fin m) (n : ℕ) : List (Tag A m) :=
  List.replicate (n-1) (.inr (i,false)) ++ [.inr (i,true)]

private theorem run_word (i : Fin m) (n : ℕ) : word (edge (A:=A)) (run i n)=.interval i.val (i.val+1) := by
  generalize u : n-1=t
  unfold run; rw [u]; clear u
  induction t with
  | zero => simp [word,edge,join]
  | succ t ih =>
    change join (.interval i.val i.val) (word edge (List.replicate t (.inr (i,false)) ++ [.inr (i,true)]))=_
    rw [ih]; simp [join]

private theorem run_ids (i : Fin m) (n : ℕ) (pos : 0<n) : ids (run (A:=A) i n)=List.replicate n i := by
  have n1 : n-1+1=n := by omega
  calc
    ids (run (A:=A) i n)=List.replicate (n-1) i++[i] := by
      unfold run ids
      rw [List.filterMap_append,List.filterMap_replicate_of_some (show component (Sum.inr (i,false) : Tag A m)=some i from rfl)]
      rfl
    _=List.replicate n i := by rw [←List.replicate_succ',n1]
  
def encoding (x : Fin m→ℕ) : List (Tag A m) := (List.finRange m).flatMap (fun i => run i (x i))

theorem encoding_ids (x : Fin m→ℕ) (pos : ∀i,0<x i) : ids (encoding (A:=A) x)=copies (List.finRange m) x := by
  unfold encoding copies
  induction List.finRange m with
  | nil => rfl
  | cons a l ih =>
    change ids (run a (x a)++l.flatMap _) = _
    rw [show ∀s t:List (Tag A m),ids (s++t)=ids s++ids t from fun s t => List.filterMap_append,run_ids _ _ (pos _),ih]
    rfl

theorem encoding_word (x : Fin m→ℕ) (pos : 0<m) : word (edge (A:=A)) (encoding x)=.interval 0 m := by
  have span (ls : List (Fin m)) (k : ℕ) (series : ls.map Fin.val=List.range' k ls.length) :
      word (edge (A:=A)) (ls.flatMap (fun i => run i (x i)))=
        if ls=[] then .empty else .interval k (k+ls.length) := by
    induction ls generalizing k with
    | nil => rfl
    | cons a ls ih =>
      simp only [List.map_cons,List.length_cons,List.range'_succ,List.cons.injEq] at series
      obtain ⟨head,tail⟩ := series
      have eq := ih (k+1) tail
      change summarize (((run a (x a)++ls.flatMap (fun i => run i (x i))).map edge))=_
      rw [List.map_append,sum_append]
      change join (word edge (run a (x a))) (word edge _) = _
      rw [run_word,eq,head]
      cases ls with
      | nil => simp [join]
      | cons b l =>
        simp only [reduceCtorEq,↓reduceIte,List.length_cons,join]
        congr 1; omega
  have eq := span (List.finRange m) 0 (by simp [List.range_eq_range'])
  have ne : List.finRange m≠[] := fun h => by have h' := congrArg List.length h; simp_all
  simpa [encoding,ne] using eq

#print axioms encoding_word
end WNPlane.SyllableTags
