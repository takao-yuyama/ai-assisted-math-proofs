import WellNestedWordProblem.RelativeSurfaceMaps.AttachmentForest

/-! An actual vertex quotient admits an attaching forest whose classes
are exactly its fibres. In each fibre attach the other vertices to
one representative. -/

namespace WellNestedWordProblem.RelativeSurfaceMaps.AttachmentForest

variable {V Q : Type} (p : V → Q) (onto : Function.Surjective p)

noncomputable def representative (q : Q) : V := (onto q).choose

theorem representative_projects (q : Q) : p (representative p onto q) = q :=
  (onto q).choose_spec

abbrev AttachmentsOfSurjection := {v : V // v ≠ representative p onto (p v)}

/-- A presentation of the exact identifications of a surjective
vertex map by an attaching forest. -/
noncomputable def ofSurjection : AttachmentForest (AttachmentsOfSurjection p onto) V where
  child := Subtype.val
  parent v := representative p onto (p v.val)
  child_injective := Subtype.val_injective
  height v := open Classical in if v = representative p onto (p v) then 0 else 1
  descends v := by
    classical
    let r := representative p onto (p v.val)
    have projected : p r = p v.val := representative_projects p onto _
    change (if r = representative p onto (p r) then 0 else 1) <
      (if v.val = representative p onto (p v.val) then 0 else 1)
    simp [projected,r,v.property]

private theorem representative_root {v : V} (h : v = representative p onto (p v)) :
    v ∉ Set.range (ofSurjection p onto).child := by
  rintro ⟨x,eq⟩
  change x.val = v at eq
  exact x.property (eq.trans (h.trans (congrArg (representative p onto ∘ p) eq).symm))

theorem terminal_ofSurjection (v : V) :
    ((ofSurjection p onto).terminal v).val = representative p onto (p v) := by
  let A := ofSurjection p onto
  by_cases h : v = representative p onto (p v)
  · exact (congrArg Subtype.val (A.terminal_root ⟨v,representative_root p onto h⟩)).trans h
  · let e : AttachmentsOfSurjection p onto := ⟨v,h⟩
    let r := A.parent e
    have r_eq : r = representative p onto (p v) := rfl
    have position : p r = p v := representative_projects p onto _
    have r_root : r ∉ Set.range A.child := representative_root p onto
      (r_eq.trans (congrArg (representative p onto) position.symm))
    have same := (A.terminal_child e).trans (A.terminal_root ⟨r,r_root⟩)
    exact (congrArg Subtype.val same).trans r_eq

theorem ofSurjection_exact (u v : V) :
    p u = p v ↔ (ofSurjection p onto).terminal u = (ofSurjection p onto).terminal v := by
  constructor
  · intro eq
    exact Subtype.ext ((terminal_ofSurjection p onto u).trans
      ((congrArg (representative p onto) eq).trans (terminal_ofSurjection p onto v).symm))
  · intro eq
    have image (z : V) : p (((ofSurjection p onto).terminal z).val) = p z :=
      (congrArg p (terminal_ofSurjection p onto z)).trans (representative_projects p onto _)
    exact (((image u).symm.trans (congrArg (p ∘ Subtype.val) eq))).trans (image v)

end WellNestedWordProblem.RelativeSurfaceMaps.AttachmentForest

#print axioms WellNestedWordProblem.RelativeSurfaceMaps.AttachmentForest.ofSurjection_exact
