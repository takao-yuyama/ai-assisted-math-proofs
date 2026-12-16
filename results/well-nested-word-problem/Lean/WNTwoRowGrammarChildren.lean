import WNTwoRowRuleSemantics

namespace WellNestedWordProblem.OrderedBranch.TwoRows
open WellNestedMCFG WellNestedWordProblem.TwoRowBlocks
variable {T N G:Type} [Group G]

private def permitted (Γ:Grammar T N) (body:List N) (i:ℕ) (w:Tuple T) : Prop :=
  (∀hi:i<body.length,Γ.Derives body[i] w) ∧ (body.length≤ i → w=[])

private theorem get_permitted {Γ:Grammar T N} {ns:List N} {args:List (Tuple T)}
    (ok:List.Forall₂ Γ.Derives ns args) (i:ℕ) : permitted Γ ns i (args.getD i []) := by
  constructor
  · intro hi
    have ha:i<args.length := ok.length_eq ▸ hi
    simpa [List.getD_eq_getElem?_getD,ha] using ok.get hi ha
  · intro late
    have ha:args.length≤ i := ok.length_eq ▸ late
    simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none ha]

private theorem realize {Γ:Grammar T N} (ns:List N) (y:ℕ→Tuple T) (good:∀i,permitted Γ ns i (y i)) :
    ∃args:List (Tuple T), List.Forall₂ Γ.Derives ns args ∧ (fun i => args.getD i [])=y := by
  let l := List.ofFn (fun i:Fin ns.length => y i.val)
  refine ⟨l,List.forall₂_of_length_eq_of_get (by simp [l]) ?_,?_⟩
  · intro i hi _
    simpa [l] using (good i).1 hi
  · funext i
    by_cases live:i<ns.length
    · simp [l,List.getD_eq_getElem?_getD,live]
    · have late : l.length≤ i := by simpa [l] using Nat.le_of_not_gt live
      simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none late,(good i).2 (Nat.le_of_not_gt live)]

private theorem update_args (xs:List (Tuple T)) (i:ℕ) (live:i<xs.length) (t:Tuple T) :
    (fun j => (xs.set i t).getD j [])=Function.update (fun j => xs.getD j []) i t := by
  funext j
  by_cases eq:j=i
  · subst j; simp [List.getD_eq_getElem?_getD,live]
  · simp [List.getD_eq_getElem?_getD,List.getElem?_set_ne (Ne.symm eq),Function.update_of_ne eq]

theorem generated_by_children {Γ:Grammar T N} (wn:Γ.WellNested) (terminal:T→G)
    (p:Rule T N) (hp:p∈Γ.rules) (r:Rows T) (ord:r.Ordered (Γ.arity p.head)) (H:Subgroup G)
    (fixed actual:List (Tuple T)) (df:List.Forall₂ Γ.Derives p.body fixed) (da:List.Forall₂ Γ.Derives p.body actual)
    (closed:∀ys,List.Forall₂ Γ.Derives p.body ys → val terminal r.u (evalTerms ys p.terms)*val terminal r.v (evalTerms ys p.terms)=1)
    (base:val terminal r.u (evalTerms fixed p.terms)∈H)
    (one:∀i:Fin actual.length,val terminal r.u (evalTerms (fixed.set i.val actual[i]) p.terms)∈H) :
    val terminal r.u (evalTerms actual p.terms)∈H := by
  rw [rule_value]
  refine generated_by_singles WellNestedWordProblem.SiblingGap.child (cellLiteral terminal) (cellVar terminal) (expand p r.u) (expand p r.v)
    (permitted Γ p.body) (fun i => fixed.getD i []) (fun i => actual.getD i []) (get_permitted df) (get_permitted da) ?_ (rule_avoids wn p hp r ord) H ?_ ?_
  · intro y good
    obtain ⟨args,der,rfl⟩ := realize p.body y good
    simpa only [rule_value] using closed args der
  · simpa only [rule_value] using base
  · intro i
    by_cases live:i<actual.length
    · have ff:i<fixed.length := df.length_eq ▸ (da.length_eq.symm ▸ live)
      have h := one ⟨i,live⟩
      rw [rule_value,update_args _ _ ff] at h
      simpa [List.getD_eq_getElem?_getD,live] using h
    · have fa : fixed.length≤ i := by rw [←df.length_eq,da.length_eq]; omega
      have ful : Function.update (fun j => fixed.getD j []) i (actual.getD i [])=(fun j => fixed.getD j []) := by
        funext j
        by_cases eq:j=i
        · subst j; simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none (Nat.le_of_not_gt live),List.getElem?_eq_none fa]
        · simp [Function.update_of_ne eq]
      rw [ful]
      simpa only [rule_value] using base

#print axioms generated_by_children
end WellNestedWordProblem.OrderedBranch.TwoRows
