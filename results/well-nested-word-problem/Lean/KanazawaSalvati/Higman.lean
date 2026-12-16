import KanazawaSalvati.Words
import Mathlib.Order.WellFoundedSet

/-! The finite-alphabet consequences of Higman's lemma used in Appendices B/C. -/

namespace WellNestedWordProblem.MCFG

theorem sublist_wqo {α : Type*} [Finite α] :
    WellQuasiOrdered (@List.Sublist α) := by
  have h := Set.PartiallyWellOrderedOn.partiallyWellOrderedOn_sublistForall₂
    (Eq : α → α → Prop)
    ((Set.finite_univ : (Set.univ : Set α).Finite).partiallyWellOrderedOn)
  have h' : WellQuasiOrdered (List.SublistForall₂ (Eq : α → α → Prop)) :=
    Set.partiallyWellOrderedOn_univ_iff.mp (by simpa using h)
  intro f
  obtain ⟨i, j, hij, hrel⟩ := h' f
  obtain ⟨l, heq, hsub⟩ := List.sublistForall₂_iff.mp hrel
  have heq' : f i = l := by simpa only [List.forall₂_eq_eq_eq] using heq
  exact ⟨i, j, hij, heq' ▸ hsub⟩

theorem minimalSubwords_finite {α : Type*} [Finite α] (X : WellNestedMCFG.Language α) :
    (minimalSubwords X).Finite := by
  have ha : IsAntichain (@List.Sublist α) (minimalSubwords X) := by
    intro u hu v hv hne huv
    exact hne (hv.2 u hu.1 huv)
  exact ha.finite_of_wellQuasiOrdered sublist_wqo

theorem exists_minimal_subword {α : Type*} [Finite α]
    (X : WellNestedMCFG.Language α) {z : WellNestedMCFG.Word α} (hz : z ∈ X) :
    ∃ u ∈ minimalSubwords X, u.Sublist z := by
  let : PartialOrder (List α) := {
    le := List.Sublist
    le_refl := List.Sublist.refl
    le_trans := fun _ _ _ => List.Sublist.trans
    le_antisymm := fun _ _ => List.Sublist.antisymm
  }
  have h : X.IsPWO :=
    Set.partiallyWellOrderedOn_of_wellQuasiOrdered sublist_wqo X
  obtain ⟨u, huz, huX, hmin⟩ := h.exists_le_minimal hz
  exact ⟨u, ⟨huX, fun v hv hvu => hvu.antisymm (hmin hv hvu)⟩, huz⟩

theorem minimalNeutral_finite {α β : Type*} [Finite α] [AddCommMonoid β]
    (weight : α → β) : (minimalNeutral weight).Finite :=
  minimalSubwords_finite _

theorem representatives_finite {α β : Type*} [Finite α] [AddCommMonoid β]
    (weight : α → β) (b : β) : (representatives weight b).Finite :=
  minimalSubwords_finite _

theorem exists_representative {α β : Type*} [Finite α] [AddCommMonoid β]
    (weight : α → β) (z : WellNestedMCFG.Word α) :
    ∃ u ∈ representatives weight (value weight z), u.Sublist z :=
  exists_minimal_subword _ rfl

@[simp] theorem representatives_zero {α β : Type*} [AddCommMonoid β]
    (weight : α → β) : representatives weight 0 = {[]} := by
  ext w
  constructor
  · intro h
    exact h.2 [] (value_nil weight) (List.nil_sublist w) |>.symm
  · intro h
    subst w
    exact ⟨value_nil weight, fun v _ hv => List.sublist_nil.mp hv⟩

end WellNestedWordProblem.MCFG
