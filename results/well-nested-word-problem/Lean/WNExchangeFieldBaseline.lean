import WNExchangeTraverseLaws

/-! Fix a single baseline assignment in an independent role field. All
coordinatewise choices with its donor succeed on an event of mass at least
the original success probability raised to 2 to the number of roles. -/
namespace WellNestedWordProblem.Exchange.FieldBaseline
open WellNestedWordProblem.Exchange.Box WellNestedWordProblem.Exchange.Baseline WellNestedWordProblem.Exchange.Atoms WellNestedWordProblem.Exchange.TraverseLaws WellNestedWordProblem.Exchange.IndependentField
variable {J X H : Type} [Fintype J] [Fintype X] [Fintype H] [DecidableEq J]

omit [Fintype J] [Fintype X] in
theorem reconstruct (ks : List J) (nd : ks.Nodup) (all : ∀j,j∈ks) (xs : List X) (len : xs.length=ks.length) :
    ∃ f : J→X, ks.map f=xs := by
  let value (j : J) := xs[ks.idxOf j]'(lt_of_lt_of_eq (List.idxOf_lt_length_of_mem (all j)) len.symm)
  refine ⟨value,?_⟩
  apply List.ext_getElem
  · simpa using len.symm
  · intro i hi h; simp only [List.getElem_map,value,nd.idxOf_getElem i (by simpa using hi)]

omit [Fintype J] [Fintype X] [DecidableEq J] in
theorem overlay (ks : List J) (old new : J→X) (mask : J→Bool) :
    select ((ks.map old).zip (ks.map new)) (ks.map mask)=ks.map (fun j => if mask j then new j else old j) := by
  induction ks with
  | nil => rfl
  | cons k ks ih => simp [List.zip,select] at ih ⊢; exact ih

theorem fix (ks : List J) (nd : ks.Nodup) (all : ∀j,j∈ks) (p : J→Law X) (h : Law H) (P : H→(J→X)→Prop) :
    ∃ b : J→X, (h.avg (fun z => chance (pi p) (P z)))^(2^ks.length) ≤
      h.avg (fun z => chance (pi p) (fun ds => ∀ mask : J→Bool,P z (fun j => if mask j then ds j else b j))) := by
  classical
  let event (z : H) (ls : List X) := ∃ field : J→X,ks.map field=ls ∧ P z field
  have reads (z : H) (f : J→X) : event z (ks.map f) ↔ P z f := by
    constructor
    · rintro ⟨v,eq,ok⟩
      have same : v=f := funext (fun i => List.map_inj_left.mp eq i (all i))
      exact same ▸ ok
    · exact fun yes => ⟨f,rfl,yes⟩
  obtain ⟨bs,len,heavy⟩ := fixed_baseline (ks.map p) h event
  obtain ⟨b,base⟩ := reconstruct ks nd all bs (by simpa using len)
  refine ⟨b,?_⟩
  rw [traverse ks nd all p,traverse ks nd all p,List.length_map,←base] at heavy
  have orig : (pi p).avg (fun f => h.avg (fun z => indicator (event z (ks.map f))))=h.avg (fun z => chance (pi p) (P z)) := by
    rw [show (pi p).avg (fun f => h.avg (fun z => indicator (event z (ks.map f))))=
      h.avg (fun z => (pi p).avg (fun f => indicator (event z (ks.map f)))) from WellNestedWordProblem.Exchange.Probability.mean_swap ..]
    apply congrArg (Law.avg h); funext z; apply congrArg (Law.avg (pi p)); funext f
    by_cases yes : P z f <;> simp_all [indicator]
  rw [orig] at heavy
  refine heavy.trans ?_
  rw [show h.avg (fun z => chance (pi p) (fun ds => ∀ mask : J→Bool,P z (fun j => if mask j then ds j else b j))) =
    (pi p).avg (fun ds => h.avg (fun z => indicator (∀mask : J→Bool,P z (fun j => if mask j then ds j else b j)))) from WellNestedWordProblem.Exchange.Probability.mean_swap ..]
  apply avg_mono; intro ds; apply avg_mono; intro z
  by_cases yes : Every ((ks.map b).zip (ks.map ds)) (event z)
  · have test (mask : J→Bool) : P z (fun j => if mask j then ds j else b j) := by
      have ok := at_choice _ (event z) yes (ks.map mask)
      rw [overlay] at ok; exact (reads _ _).mp ok
    simp [indicator,yes,test]
  · simp [indicator,yes]; split <;> norm_num

#print axioms fix
end WellNestedWordProblem.Exchange.FieldBaseline
