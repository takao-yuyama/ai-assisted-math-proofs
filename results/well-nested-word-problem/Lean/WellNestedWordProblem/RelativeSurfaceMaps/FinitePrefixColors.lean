import Mathlib.Data.List.Chain
import Mathlib.Tactic

/-! A finite-prefix argument for reduced paths in a rooted graph.
At a prefix, the forward directions may depend on the prefix itself. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.FinitePrefix

variable {A : Type} (valid : List A → Prop) (depth : ℕ)

/-- A long valid word extending a particular prefix. -/
def FarExtension (p q : List A) : Prop :=
  valid q ∧ depth ≤ q.length ∧ p <+: q

private theorem child_prefix {p q : List A}
    (h : p <+: q) (longer : p.length < q.length) :
    ∃ a, p ++ [a] <+: q := by
  obtain ⟨suffix, rfl⟩ := h
  cases suffix with
  | nil => simp at longer
  | cons a tail => exact ⟨a,tail,by simp [List.append_assoc]⟩

/-- Colours of sufficiently long words coincide if the surviving
turns at every prefix connect its children and each turn has a pair
of long continuations with equal colour. -/
theorem constant_of_turns
    (colour : List A → Bool) (turn : List A → A → A → Prop)
    (prefix_valid : ∀ ⦃p q⦄, valid q → p <+: q → valid p)
    (stable : ∀ ⦃p q⦄, FarExtension valid depth p q → depth ≤ p.length →
      colour p = colour q)
    (connected : ∀ p, valid p → ∀ paint : A → Bool,
      (∀ a b, valid (p ++ [a]) → valid (p ++ [b]) → turn p a b → paint a = paint b) →
      ∀ a b, valid (p ++ [a]) → valid (p ++ [b]) → paint a = paint b)
    (witness : ∀ p a b, valid (p ++ [a]) → valid (p ++ [b]) → turn p a b →
      ∃ u v, FarExtension valid depth (p ++ [a]) u ∧
        FarExtension valid depth (p ++ [b]) v ∧ colour u = colour v)
    (root : valid []) :
    ∀ u v, valid u → valid v → depth ≤ u.length → depth ≤ v.length → colour u = colour v := by
  classical
  have prune (left : ℕ) : ∀ p, p.length + left = depth → valid p →
      ∀ u v, FarExtension valid depth p u → FarExtension valid depth p v → colour u = colour v := by
    induction left with
    | zero =>
      intro p atDepth _ u v hu hv
      have enough : depth ≤ p.length := by simpa using atDepth.symm.le
      exact (stable hu enough).symm.trans (stable hv enough)
    | succ left ih =>
      intro p atDepth good u v hu hv
      let paint (a : A) : Bool :=
        if h : ∃ q, FarExtension valid depth (p ++ [a]) q then colour h.choose else false
      have agrees (a : A) (q : List A) (hq : FarExtension valid depth (p ++ [a]) q) :
          paint a = colour q := by
        have h : ∃ r, FarExtension valid depth (p ++ [a]) r := ⟨q,hq⟩
        have level : (p ++ [a]).length + left = depth := by
          simp only [List.length_append,List.length_singleton]
          omega
        exact (dite_eq_left h).trans (ih (p ++ [a]) level (prefix_valid hq.1 hq.2.2)
          h.choose q h.choose_spec hq)
      have onTurn (a b : A) (ha : valid (p ++ [a])) (hb : valid (p ++ [b]))
          (edge : turn p a b) : paint a = paint b := by
        obtain ⟨q,r,l,r',same⟩ := witness p a b ha hb edge
        exact (agrees a q l).trans (same.trans (agrees b r r').symm)
      obtain ⟨a,atA⟩ := child_prefix hu.2.2 (by have := hu.2.1; omega)
      obtain ⟨b,atB⟩ := child_prefix hv.2.2 (by have := hv.2.1; omega)
      have same := connected p good paint onTurn a b (prefix_valid hu.1 atA) (prefix_valid hv.1 atB)
      exact (agrees a u ⟨hu.1,hu.2.1,atA⟩).symm.trans
        (same.trans (agrees b v ⟨hv.1,hv.2.1,atB⟩))
  intro u v hu hv longU longV
  exact prune depth [] (by simp) root u v ⟨hu,longU,List.nil_prefix⟩ ⟨hv,longV,List.nil_prefix⟩

end WellNestedWordProblem.RelativeSurfaceMaps.FinitePrefix

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.FinitePrefix.constant_of_turns
