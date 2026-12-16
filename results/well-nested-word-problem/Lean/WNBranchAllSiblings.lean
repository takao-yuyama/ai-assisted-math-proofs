import WNBranchBlueSibling

/-! All derivable sibling choices may be replaced, one position at a
time. Varying the selected child itself leaves its hole markers intact. -/
namespace WellNestedWordProblem.OrderedBranch.Circular
open WellNestedMCFG
variable {T N G A B Y : Type} [Group G]

theorem coordinates {R : N→A→Prop} (fallback : A) {ns : List N} {u v : List A}
    (hu : List.Forall₂ R ns u) (hv : List.Forall₂ R ns v) (F : List A→Y)
    (same : ∀ b s t,List.Forall₂ R ns s → List.Forall₂ R ns t →
      (∀i,i≠b → s.getD i fallback=t.getD i fallback) → F s=F t) : F u=F v := by
  induction hu generalizing v F with
  | nil => cases hv; rfl
  | @cons h a ns s ha hs ih =>
    cases hv with
    | @cons _ b _ t hb ht =>
      refine (same 0 (a::s) (b::s) (.cons ha hs) (.cons hb hs) ?_).trans ?_
      · intro i ne; cases i with | zero => exact (ne rfl).elim | succ j => rfl
      · apply ih ht (fun z => F (b::z))
        intro i s t hs ht off
        apply same (i+1) _ _ (.cons hb hs) (.cons hb ht)
        intro j ne
        cases j with
        | zero => rfl
        | succ j => exact off j (fun eq => ne (congrArg Nat.succ eq))

theorem fixed_values {Γ : Grammar T N} (wn : Γ.WellNested) {p : Rule T N} (rule : p∈Γ.rules)
    {O} (ctx : Branch Γ p.head O) (ev : T→G) (unit : ∀w∈Γ.language,(w.map ev).prod=1)
    (a : ℕ) (u v : List (Tuple T)) (hu : List.Forall₂ Γ.Derives p.body u) (hv : List.Forall₂ Γ.Derives p.body v) :
    circleValue ((scope O p).map (visible ev u a))=circleValue ((scope O p).map (visible ev v a)) := by
  apply coordinates [] hu hv (fun t => circleValue ((scope O p).map (visible ev t a)))
  intro b s t hs ht off
  by_cases ne : a≠b
  · exact sibling_values wn rule ctx ev unit ne s t hs ht off
  · have e : a=b := Classical.not_not.mp ne
    subst b
    apply congrArg circleValue
    apply List.map_congr_left
    rintro (x|⟨i,j⟩) _
    · rfl
    · by_cases eq : i=a
      · simp [visible,eq]
      · simp only [visible,if_neg eq,atomValue,evalSymbol,off i eq]

#print axioms fixed_values
end WellNestedWordProblem.OrderedBranch.Circular
