import WNExchangeAddress
import WNExchangeStageReduction

/-! Contract all homogeneous children of the node picked by the grammar.
Two accepted exchanges which differ only at this node give exactly the two
sides of the probability induction's four-corner identity. -/
namespace WellNestedWordProblem.Exchange.CornerNode
open WellNestedWordProblem.Exchange.Minority WellNestedWordProblem.Exchange.Expand WellNestedWordProblem.Exchange.Address WellNestedWordProblem.Exchange.Mixed
variable {G I : Type} [Group G] {d : Nat}

theorem homogeneous (t : Tree d I) (h : G) (row : I→G) (o : List (Fin d)→Op d G)
    (same : ∀ i,Within (.leaf i) t → row i=h) (fixed : ∀ p,(o p).apply (fun _ => h)=h) :
    evaluate o row t=h := by
  induction t generalizing o with
  | leaf i => exact same i (.root _)
  | node children ih =>
    have sub (j) := ih j (fun p => o (j::p)) (fun i hi => same i (.child j hi)) (fun p => fixed (j::p))
    exact (congrArg (Op.apply (o [])) (funext sub)).trans (fixed [])

def jobs (cf : Fin d→G) (sign : Fin d→Bool) (minor : Finset (Fin d)) :=
  (List.finRange d).map (fun j => (cf j,sign j,decide (j∈minor)))

omit [Group G] in
theorem jobs_count (cf : Fin d→G) (sign : Fin d→Bool) (minor : Finset (Fin d)) :
    (jobs cf sign minor).countP (fun j => j.2.2)=minor.card := by
  unfold jobs
  rw [List.countP_map]
  change (List.finRange d).countP (fun j => decide (j∈minor))=minor.card
  rw [List.countP_eq_length_filter]
  have eq : ((List.finRange d).filter (fun j => decide (j∈minor))).toFinset=minor := by ext i; simp
  rw [←List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _),eq]

theorem at_node (children : Fin d→Tree d I) (minor : Finset (Fin d)) (row : I→G) (h h' : G)
    (o : List (Fin d)→Op d G) (p : List (Fin d)) (f : Fin d→G) (sg : Fin d→Bool)
    (cf : (o p).coeff=f) (sig : (o p).sign=sg)
    (picks : ∀ j i, Within (.leaf i) (children j) → row i=if j∈minor then h' else h)
    (fix₀ : ∀ q,(o q).apply (fun _ => h)=h) (fix₁ : ∀ q,(o q).apply (fun _ => h')=h') :
    evaluate (fun q => o (p++q)) row (.node children)=(F h (o p).u (o p).v h' (jobs f sg minor))⁻¹ := by
  have child (j : Fin d) : evaluate (fun q => o (p++j::q)) row (children j)=if j∈minor then h' else h := by
    apply homogeneous _ _ row _ (fun i hi => picks j i hi)
    intro q
    split <;> first | apply fix₁ | apply fix₀
  simp only [evaluate,List.append_nil,Op.apply,child,cf,sig,F,jobs,List.map_map,Function.comp_def,decide_eq_true_eq]

theorem four {tree : Tree d I} {p : List (Fin d)} {kids : Fin d→Tree d I}
    (atP : At p (.node kids) tree) (minor : Finset (Fin d)) (row : I→G) (h h' : G)
    (o O : List (Fin d)→Op d G) (f : Fin d→G) (sg : Fin d→Bool)
    (coeff : (o p).coeff=f) (sign : (o p).sign=sg) (coeff' : (O p).coeff=f) (sign' : (O p).sign=sg)
    (picks : ∀ j i, Within (.leaf i) (kids j) → row i=if j∈minor then h' else h)
    (fix0 : ∀ q,(o q).apply (fun _ => h)=h) (fix1 : ∀ q,(o q).apply (fun _ => h')=h')
    (fix0' : ∀ q,(O q).apply (fun _ => h)=h) (fix1' : ∀ q,(O q).apply (fun _ => h')=h')
    (unchanged : ∀ q,q≠p → o q=O q) (exterior : G)
    (left : evaluate o row tree*exterior=1) (right : evaluate O row tree*exterior=1) :
    F h (o p).u (o p).v h' (jobs f sg minor) = F h (O p).u (O p).v h' (jobs f sg minor) := by
  have eq := localize atP row o O (fun q off => unchanged _ (fun hq => off (hq ▸ List.prefix_refl p)))
    (mul_right_cancel (left.trans right.symm))
  rwa [at_node kids minor row h h' o p f sg coeff sign picks fix0 fix1,
      at_node kids minor row h h' O p f sg coeff' sign' picks fix0' fix1',inv_inj] at eq

#print axioms four
#print axioms jobs_count
end WellNestedWordProblem.Exchange.CornerNode
