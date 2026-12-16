import GroupTree
import Mathlib.Basic.ExistsUnique

/-! A rooted tree can be recovered from a symmetric adjacency relation
by identifying the unique lower neighbor at each positive level. -/

namespace MullerSchupp.GroupTree

structure Levels {V : Type} (adj : V → V → Prop) where
  root : V
  height : V → Nat
  root_zero : height root = 0
  zero_root : ∀ v, height v = 0 → v = root
  symmetric : ∀ ⦃v w⦄, adj v w → adj w v
  step : ∀ {v w}, adj v w → height w + 1 = height v ∨ height v + 1 = height w
  down : ∀ v, v ≠ root → ∃! w, adj v w ∧ height w + 1 = height v

namespace Levels

variable {V : Type} {adj : V → V → Prop} (L : Levels adj)

noncomputable def parent (v : V) : V := by
  classical
  exact if nv : v = L.root then L.root else (L.down v nv).exists.choose

theorem parent_spec {v : V} (nv : v ≠ L.root) :
    adj v (L.parent v) ∧ L.height (L.parent v) + 1 = L.height v := by
  classical
  simpa only [parent, dite_eq_right nv] using (L.down v nv).exists.choose_spec

noncomputable def rooted : Rooted V where
  root := L.root
  parent := L.parent
  height := L.height
  root_zero := L.root_zero
  zero_root := L.zero_root
  lower _ nv := (L.parent_spec nv).2

theorem parent_eq_of_lower {v w : V} (edge : adj v w) (height : L.height w + 1 = L.height v) :
    v ≠ L.root ∧ L.parent v = w := by
  have nv : v ≠ L.root := by
    intro eq
    rw [eq, L.root_zero] at height
    omega
  exact ⟨nv, ExistsUnique.unique (L.down v nv) (L.parent_spec nv) ⟨edge,height⟩⟩

theorem adjacency {v w : V} : L.rooted.Adj v w ↔ adj v w := by
  constructor
  · rintro (⟨nv,rfl⟩ | ⟨nw,rfl⟩)
    · exact (L.parent_spec nv).1
    · exact L.symmetric (L.parent_spec nw).1
  · intro edge
    rcases L.step edge with h | h
    · exact Or.inl (L.parent_eq_of_lower edge h)
    · exact Or.inr (L.parent_eq_of_lower (L.symmetric edge) h)

variable {G : Type} [MullerSchupp.GroupComparisons.GroupLaw G]

/-- An action can be specified using the original adjacency relation. -/
def action (move : G → V → V)
    (unit : ∀ v, move MullerSchupp.GroupComparisons.GroupLaw.one v = v)
    (mul : ∀ g h v, move (MullerSchupp.GroupComparisons.GroupLaw.mul g h) v = move g (move h v))
    (preserve : ∀ g {v w}, adj v w → adj (move g v) (move g w)) : Action G V L.rooted where
  act := move
  unit := unit
  mul := mul
  edge g {_v _w} h := L.adjacency.mpr (preserve g (L.adjacency.mp h))

end Levels
end MullerSchupp.GroupTree

#print axioms MullerSchupp.GroupTree.Levels.adjacency
