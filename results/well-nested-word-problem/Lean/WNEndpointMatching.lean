import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Relation

/-! Endpoint matching for a finite closed polygon. At a vertex x of a tree,
dir x y is the branch in which y lies. A segment transits x precisely when its
two non-x endpoints have different directions. The proof uses no local finiteness
of the tree. It also applies to an arbitrary system of cuts with this reading. -/
namespace WellNestedWordProblem.EndpointMatching

variable {I V B C : Type*}

/-- A turn through x contributed by a genuine, nondegenerate crossing segment. -/
inductive Turn (s t : I → V) (dir : V → V → B) (x : V) : B → B → Prop
  | cross (i : I) (hs : s i ≠ x) (ht : t i ≠ x)
      (ne : dir x (s i) ≠ dir x (t i)) : Turn s t dir x (dir x (s i)) (dir x (t i))

/-- A zero-length segment gets its own label; it can only be matched to itself. -/
private noncomputable def label (s t : I → V) (col : V → V → C) (i : I) : I ⊕ (V × C) :=
  open Classical in if s i = t i then .inl i else .inr (s i,col (s i) (t i))

/-- If the color on either side of a segment away from x is conserved, then
outgoing endpoint colors at x and incoming endpoint colors at x match. -/
private theorem match_colors [Fintype I] (s t : I → V) (next : I ≃ I)
    (closed : ∀ i, t i = s (next i)) (col : V → V → C)
    (transport : ∀ x i, s i ≠ x → t i ≠ x → col x (s i) = col x (t i)) :
    ∃ perm : I ≃ I, ∀ i, label s t col i = label t s col (perm i) := by
  classical
  have counts (l : I ⊕ (V × C)) :
      Fintype.card {i // label s t col i = l} = Fintype.card {i // label t s col i = l} := by
    rw [Fintype.card_subtype, Fintype.card_subtype, Finset.card_filter, Finset.card_filter]
    cases l with
    | inl k =>
      apply Finset.sum_congr rfl
      intro i _
      by_cases e : s i = t i
      · simp [label,e]
      · simp [label,e,Ne.symm e]
    | inr l =>
      obtain ⟨x,c⟩ := l
      let val (v : V) : ℕ := if v ≠ x ∧ col x v = c then 1 else 0
      have cycle : ∑ i, val (t i) = ∑ i, val (s i) := by
        simpa only [closed] using next.sum_comp (fun i => val (s i))
      have flux (i : I) :
          (if label s t col i = Sum.inr (x,c) then 1 else 0) + val (s i) =
          (if label t s col i = Sum.inr (x,c) then 1 else 0) + val (t i) := by
        by_cases coinc : s i = t i
        · simp [label,coinc]
        · by_cases h : s i = x <;> by_cases k : t i = x
          · exact False.elim (coinc (h.trans k.symm))
          · simp [label,val,h,k,Ne.symm k]
          · simp [label,val,h,k,Ne.symm h]
          · simp [label,val,coinc,Ne.symm coinc,h,k,transport x i h k]
      have sum := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => flux i)
      simp only [Finset.sum_add_distrib,cycle] at sum
      exact Nat.add_right_cancel sum
  let e (l : I ⊕ (V × C)) := Fintype.equivOfCardEq (counts l)
  exact ⟨Equiv.ofFiberEquiv e,fun i => (Equiv.ofFiberEquiv_map e i).symm⟩

/-- For each initial endpoint, gives a different terminal endpoint at the same
vertex. The first incident edge and the last incident edge are linked by a chain
of actual crossing segments through this vertex. An empty segment is paired
with itself. All finitely many endpoints are matched simultaneously. -/
theorem match_endpoints [Fintype I] (s t : I → V) (next : I ≃ I)
    (closed : ∀ i, t i = s (next i)) (dir : V → V → B) :
    ∃ perm : I ≃ I, ∀ i,
      s i = t (perm i) ∧ (s i = t i → perm i = i) ∧
      (s i ≠ t i → Relation.EqvGen (Turn s t dir (s i))
        (dir (s i) (t i)) (dir (s i) (s (perm i)))) := by
  classical
  let col (x v : V) : (Σ u, Quot (Turn s t dir u)) := ⟨x,Quot.mk _ (dir x v)⟩
  obtain ⟨p,match_p⟩ := match_colors s t next closed col (by
    intro x i hs ht
    apply congrArg (Sigma.mk x)
    by_cases h : dir x (s i) = dir x (t i)
    · rw [h]
    · exact Quot.sound (.cross i hs ht h))
  refine ⟨p,fun i => ?_⟩
  have eq := match_p i
  by_cases h : s i = t i
  · have hp : p i = i := by
      by_cases e : t (p i) = s (p i)
      · simpa [label,h,e,eq_comm] using eq
      · simp [label,h,e] at eq
    exact ⟨by rw [hp]; exact h, fun _ => hp,fun n => (n h).elim⟩
  · have e : t (p i) ≠ s (p i) := by
      intro a; simp [label,h,a] at eq
    have edge : s i = t (p i) ∧ col (s i) (t i) = col (t (p i)) (s (p i)) := by
      simpa [label,h,e] using eq
    obtain ⟨vertex, same⟩ := edge
    refine ⟨vertex,fun f => (h f).elim,fun _ => ?_⟩
    have both : col (s i) (t i) = col (s i) (s (p i)) :=
      same.trans (congrArg (fun z => col z (s (p i))) vertex.symm)
    exact Quot.eqvGen_exact (eq_of_heq (Sigma.mk.inj both).2)

#print axioms match_endpoints

end WellNestedWordProblem.EndpointMatching
