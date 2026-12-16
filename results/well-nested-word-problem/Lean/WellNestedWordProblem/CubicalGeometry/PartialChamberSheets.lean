import WellNestedWordProblem.CubicalGeometry.ChamberMonodromy

/-! Some sheets of one base edge can be glued before other
sheets of that edge. The edge relations are partial matchings,
and completion at every sheet recovers the permutation reading. -/
namespace WellNestedWordProblem.CubicalGeometry.SquarePaths

noncomputable section

variable {V U : Type}

/-- A corner lifts whenever both incident edge matchings are present.
This is the square condition for a partially glued chamber cover. -/
structure PartialChamberSheets (B : Graded V) (U : Type) where
  edge : V→V→U→U→Prop
  inverse : ∀ {x y},B.edge x y → ∀ s t,edge x y s t ↔ edge y x t s
  unique : ∀ {x y},B.edge x y → ∀ {s t t'},edge x y s t → edge x y s t' → t=t'
  square : ∀ {x y z w},B.edge x y → B.edge y w → B.edge x z → B.edge z w →
    y≠z → x≠w → ∀ {s t u},edge x y s t → edge x z s u →
      ∃ v,edge y w t v ∧ edge z w u v

variable {B : Graded V} (P : PartialChamberSheets B U)

def PartialChamberSheets.addColor (fresh : V→V→U→U→Prop)
    (inverse : ∀ {x y},B.edge x y → ∀ s t,fresh x y s t ↔ fresh y x t s)
    (unique : ∀ {x y},B.edge x y → ∀ {s t t'},fresh x y s t → fresh x y s t' → t=t')
    (separate : ∀ {x y},B.edge x y → ∀ {s t t'},P.edge x y s t → fresh x y s t' → False)
    (noncrossing : ∀ {x y z w},B.edge x y → B.edge y w → B.edge x z → B.edge z w →
      y≠z → x≠w → ∀ {s t u},fresh x y s t → fresh x z s u → False)
    (mixed : ∀ {x y z w}, B.edge x y → B.edge y w → B.edge x z → B.edge z w →
      y≠z → x≠w → ∀ {s t u},P.edge x y s t → fresh x z s u →
        ∃ v,fresh y w t v ∧ P.edge z w u v) : PartialChamberSheets B U where
  edge x y s t := P.edge x y s t ∨ fresh x y s t
  inverse e s t := or_congr (P.inverse e s t) (inverse e s t)
  unique e := by
    intro s t t' left right
    rcases left with h|h <;> rcases right with k|k
    · exact P.unique e h k
    · exact (separate e h k).elim
    · exact (separate e k h).elim
    · exact unique e h k
  square := by
    intro x y z w xy yw xz zw different diag s t u left right
    rcases left with h|h <;> rcases right with k|k
    · obtain ⟨v,l,r⟩ := P.square xy yw xz zw different diag h k
      exact ⟨v,.inl l,.inl r⟩
    · obtain ⟨v,l,r⟩ := mixed xy yw xz zw different diag h k
      exact ⟨v,.inr l,.inl r⟩
    · obtain ⟨v,l,r⟩ := mixed xz zw xy yw different.symm diag k h
      exact ⟨v,.inl r,.inr l⟩
    · exact (noncrossing xy yw xz zw different diag h k).elim

variable (total : ∀ {x y},B.edge x y → ∀ s,∃ t,P.edge x y s t)

private def PartialChamberSheets.edgeEquiv {x y : V} (e : B.edge x y) : Equiv.Perm U where
  toFun s := (total e s).choose
  invFun t := (total (B.symm e) t).choose
  left_inv s := by
    have forward := (total e s).choose_spec
    have backward := (P.inverse e _ _).mp forward
    exact P.unique (B.symm e) (total (B.symm e) (total e s).choose).choose_spec backward
  right_inv t := by
    have backward := (total (B.symm e) t).choose_spec
    have forward := (P.inverse (B.symm e) _ _).mp backward
    exact P.unique e (total e (total (B.symm e) t).choose).choose_spec forward

def PartialChamberSheets.closedReading (x y : V) : Equiv.Perm U :=
  open Classical in if e : B.edge x y then (P.edgeEquiv (fun e=>total e) e).symm else 1

include total in
theorem PartialChamberSheets.reading_iff {x y : V} (e : B.edge x y) (s t : U) :
    P.closedReading (fun e=>total e) x y t=s ↔ P.edge x y s t := by
  classical
  rw [PartialChamberSheets.closedReading,dite_eq_left e]
  constructor
  · intro eq
    change (total (B.symm e) t).choose=s at eq
    exact eq ▸ (P.inverse (B.symm e) _ _).mp (total (B.symm e) t).choose_spec
  · intro edge
    exact P.unique (B.symm e) (total (B.symm e) t).choose_spec ((P.inverse e s t).mp edge)

include total in
theorem PartialChamberSheets.reading_closed : Closed B (P.closedReading (fun e=>total e)) where
  inverse := by
    intro x y e
    apply Equiv.ext
    intro s
    change P.closedReading (fun e=>total e) y x s=(P.closedReading (fun e=>total e) x y).symm s
    apply (P.reading_iff (fun e=>total e) (B.symm e) _ _).mpr
    apply (P.inverse e _ _).mp
    apply (P.reading_iff (fun e=>total e) e _ _).mp
    exact Equiv.apply_symm_apply _ _
  square := by
    intro x y z w xy yw xz zw different diag
    apply Equiv.ext
    intro t
    let read := P.closedReading (fun e=>total e)
    let a := read y w t
    let s := read x y a
    change s=read x z (read z w t)
    have l : P.edge x y s a := (P.reading_iff (fun e=>total e) xy _ _).mp rfl
    have r : P.edge y w a t := (P.reading_iff (fun e=>total e) yw _ _).mp rfl
    obtain ⟨b,readB⟩ := total xz s
    obtain ⟨last,wY,wZ⟩ := P.square xy yw xz zw different diag l readB
    have eq := P.unique yw wY r
    have endpoint : read z w t=b := (P.reading_iff (fun e=>total e) zw _ _).mpr (eq ▸ wZ)
    rw [endpoint]
    exact ((P.reading_iff (fun e=>total e) xz _ _).mpr readB).symm

end
end WellNestedWordProblem.CubicalGeometry.SquarePaths

#print axioms WellNestedWordProblem.CubicalGeometry.SquarePaths.PartialChamberSheets.reading_closed
