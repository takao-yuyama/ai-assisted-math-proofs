import Marsh.WellNested.Stack
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.Range

/-! The indexed simulation needs only expression nodes occurring in the
finite production programs and the initial call. The same finite set
serves for nonterminals and stack symbols. -/

namespace Marsh.MCFG

open WellNestedMCFG

open Set

variable {α N : Type*} {G : Grammar α N}

/-- Immediate subexpressions whose evaluation can be requested by a rule. -/
def Expr.children : Expr α N → List (Expr α N)
  | .append a b => [a, b]
  | .call _ es => es
  | _ => []

private theorem Expr.child_size_lt {e x : Expr α N} (hx : x ∈ e.children) : sizeOf x < sizeOf e := by
  cases e with
  | append a b =>
    simp only [Expr.children, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> rw [Expr.append.sizeOf_spec] <;> omega
  | call A es =>
    have h := List.sizeOf_lt_of_mem (show x ∈ es from hx)
    rw [Expr.call.sizeOf_spec]
    omega
  | empty | literal | param => simp [Expr.children] at hx

private def Expr.ChildClosed (s : Set (Expr α N)) : Prop :=
  ∀ ⦃e⦄, e ∈ s → ∀ x ∈ e.children, x ∈ s

private theorem Expr.exists_finite_childClosed (e : Expr α N) :
    ∃ s : Set (Expr α N), s.Finite ∧ e ∈ s ∧ Expr.ChildClosed s := by
  classical
  induction n : sizeOf e using Nat.strong_induction_on generalizing e with
  | h n ih =>
    let kids := e.children.toFinset
    have chooseSet (x : kids) : ∃ s : Set (Expr α N), s.Finite ∧ (x : Expr α N) ∈ s ∧ Expr.ChildClosed s := by
      have hx : (x : Expr α N) ∈ e.children := List.mem_toFinset.mp x.2
      exact ih _ (n ▸ Expr.child_size_lt hx) x rfl
    choose s hs mem closed using chooseSet
    refine ⟨{e} ∪ ⋃ x : kids, s x, (finite_singleton e).union (Set.finite_iUnion hs), Or.inl rfl, ?_⟩
    intro y h x hx
    rcases h with h | h
    · have eq : y = e := h
      subst y
      exact Or.inr (Set.mem_iUnion.mpr ⟨⟨x, List.mem_toFinset.mpr hx⟩, mem _⟩)
    · obtain ⟨b, hb⟩ := Set.mem_iUnion.mp h
      exact Or.inr (Set.mem_iUnion.mpr ⟨b, closed b hb x hx⟩)

private theorem Compiled.exists_finite_states (C : Compiled G) :
    ∃ s : Set (Expr α N), s.Finite ∧ Expr.call G.start [] ∈ s ∧
      (∀ p, C.program p ∈ s) ∧ Expr.ChildClosed s := by
  classical
  let seeds : Set (Expr α N) := {Expr.call G.start []} ∪ Set.range C.program
  have : Finite G.rules := G.rules_finite.to_subtype
  have fs : seeds.Finite := (finite_singleton _).union (Set.finite_range _)
  have : Finite seeds := fs.to_subtype
  choose s hs hmem hc using fun e : seeds => Expr.exists_finite_childClosed e.val
  refine ⟨⋃ a : seeds, s a, Set.finite_iUnion hs, ?_, ?_, ?_⟩
  · exact Set.mem_iUnion.mpr ⟨⟨_, Or.inl rfl⟩, hmem _⟩
  · intro p
    exact Set.mem_iUnion.mpr ⟨⟨_, Or.inr ⟨p, rfl⟩⟩, hmem _⟩
  · intro e he x hx
    obtain ⟨a, ha⟩ := Set.mem_iUnion.mp he
    exact Set.mem_iUnion.mpr ⟨a, hc a ha x hx⟩

variable (C : Compiled G) (s : Set (Expr α N))

/-- Use only the rules whose symbols are in the finite state set. -/
private def Compiled.finiteRules : ReturnReplay.Grammar s s α
  | .finish a w => C.Rules (.finish a.val w)
  | .pass a b => C.Rules (.pass a.val b.val)
  | .branch a b c => C.Rules (.branch a.val b.val c.val)
  | .push a b f => C.Rules (.push a.val b.val f.val)
  | .pop a f b => C.Rules (.pop a.val f.val b.val)

variable {s C}

private theorem Compiled.finiteRules_sound {a : s} {stack : List s} {w : Word α}
    (h : ReturnReplay.Derives (C.finiteRules s) a stack w) :
    C.Runs a.val (stack.map Subtype.val) w := by
  induction h with
  | finish rule => exact .finish rule
  | pass rule _ ih => exact .pass rule ih
  | branch rule _ _ ih₁ ih₂ => exact .branch rule ih₁ ih₂
  | push rule _ ih => exact .push rule ih
  | pop rule _ ih => exact .pop rule ih

private theorem Compiled.finiteRules_complete (closed : Expr.ChildClosed s)
    (programs : ∀ p, C.program p ∈ s) {e : Expr α N} {ξ : List (Expr α N)} {w : Word α}
    (h : C.Runs e ξ w) : ∀ (a : s) (stack : List s), a.val = e → stack.map Subtype.val = ξ →
      ReturnReplay.Derives (C.finiteRules s) a stack w := by
  induction h with
  | finish rule =>
    intro a stack ha _
    apply ReturnReplay.Derives.finish
    change C.Rules (.finish a.val _)
    rwa [ha]
  | pass rule => cases rule
  | @branch x l r σ u v rule _ _ ih₁ ih₂ =>
    cases rule
    intro a stack ha hstack
    have hx : Expr.append l r ∈ s := ha ▸ a.property
    let left : s := ⟨l, closed hx _ (by simp [Expr.children])⟩
    let right : s := ⟨r, closed hx _ (by simp [Expr.children])⟩
    refine .branch ?_ (ih₁ left stack rfl hstack) (ih₂ right stack rfl hstack)
    change C.Rules (.branch a.val l r)
    rw [ha]
    exact .append l r
  | push rule _ ih =>
    cases rule with
    | call p args size =>
      intro a stack ha hstack
      let b : s := ⟨C.program p, programs p⟩
      refine .push (f := a) ?_ (ih b (a :: stack) rfl ?_)
      · change C.Rules (.push a.val b.val a.val)
        rw [ha]
        exact .call p args size
      · simp [ha, hstack]
  | @pop x f target σ v rule _ ih =>
    cases rule with
    | @param A args i _ atIndex =>
      intro a stack ha hstack
      obtain ⟨f, tail, rfl, hf, ht⟩ := List.map_eq_cons_iff.mp hstack
      have bmem := closed f.property _ (by
        rw [hf]
        exact List.mem_of_getElem? atIndex)
      let b : s := ⟨_, bmem⟩
      refine .pop ?_ (ih b tail rfl ht)
      change C.Rules (.pop a.val f.val b.val)
      rw [ha, hf]
      exact .param atIndex

private theorem Compiled.finish_length_le_one {e : Expr α N} {w : Word α}
    (rule : C.Rules (.finish e w)) : w.length ≤ 1 := by
  cases rule <;> simp

/-- Every finite well-nested MCFG has a finite indexed simulation in binary
push/pop form with terminal productions of length at most one. -/
theorem Grammar.exists_normalized_indexed_grammar (G : Grammar α N) (hwn : G.WellNested) :
    ∃ (s : Set (Expr α N)) (_ : s.Finite) (a : s)
      (R : ReturnReplay.Grammar s s α),
      (∀ b w, R (.finish b w) → w.length ≤ 1) ∧
      ∀ w, ReturnReplay.Derives R a [] w ↔ w ∈ G.language := by
  let C := Grammar.compile G hwn
  obtain ⟨s, finite, rootMem, programs, closed⟩ := C.exists_finite_states
  let a : s := ⟨Expr.call G.start [], rootMem⟩
  refine ⟨s, finite, a, C.finiteRules s, ?_, fun w => ⟨?_, ?_⟩⟩
  · exact fun _ _ rule => Compiled.finish_length_le_one rule
  · exact fun h => (C.start_iff w).mp (Compiled.finiteRules_sound h)
  · exact fun h => Compiled.finiteRules_complete closed programs ((C.start_iff w).mpr h) a [] rfl rfl

end Marsh.MCFG
