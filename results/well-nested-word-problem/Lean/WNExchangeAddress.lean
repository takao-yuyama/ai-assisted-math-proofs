import WNExchangeSubtree

/-! A node selected by the grammar has a concrete address. Changing its
auxiliary data preserves each outside sibling. Equality of the two full
expanded evaluations therefore implies equality at that exact node. -/
namespace WellNestedWordProblem.Exchange.Address
open WellNestedWordProblem.Exchange.Minority WellNestedWordProblem.Exchange.Expand
variable {d : Nat} {I G : Type} [Group G]

inductive At : List (Fin d) → Tree d I → Tree d I → Prop where
  | here (t : Tree d I) : At [] t t
  | down {path : List (Fin d)} {v : Tree d I} {f : Fin d → Tree d I} (j : Fin d) :
      At path v (f j) → At (j::path) v (.node f)

theorem address {v t : Tree d I} (inside : Within v t) : ∃ p, At p v t := by
  induction inside with
  | root => exact ⟨[],.here _⟩
  | child j _ ih => obtain ⟨p,step⟩ := ih; exact ⟨j::p,.down j step⟩

theorem localize {p : List (Fin d)} {v t : Tree d I} (atV : At p v t) (row : I → G)
    (o o' : List (Fin d) → Op d G) (outside : ∀ q, ¬p <+: q → o q=o' q)
    (equal : evaluate o row t=evaluate o' row t) :
    evaluate (fun q => o (p++q)) row v = evaluate (fun q => o' (p++q)) row v := by
  induction atV generalizing o o' with
  | here t => simpa using equal
  | @down path v f j below ih =>
    have root : o [] = o' [] := outside [] (by simp)
    have other (i : Fin d) (ne : i≠j) : (fun q => o (i::q))=(fun q => o' (i::q)) := by
      funext q
      exact outside _ (by simp [List.cons_prefix_cons,Ne.symm ne])
    have sub := cancel_child (o []) j (fun i => evaluate (fun q => o (i::q)) row (f i))
      (fun i => evaluate (fun q => o' (i::q)) row (f i)) (fun i ne => by rw [other i ne])
      (by simpa only [evaluate,←root] using equal)
    exact ih (fun q => o (j::q)) (fun q => o' (j::q))
      (fun q off => outside _ (by simpa only [List.cons_prefix_cons,eq_self,true_and] using off)) sub

#print axioms localize
end WellNestedWordProblem.Exchange.Address
