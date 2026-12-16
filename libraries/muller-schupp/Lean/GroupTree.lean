import GrammarDifferences
import FreeWordProblem

/-! A simple tree specified by a rooted parent relation, ordinary undirected
edges, and a group action by automorphisms. The action may move the root. -/
namespace MullerSchupp.GroupTree
open MullerSchupp.GroupComparisons (GroupLaw)

structure Rooted (V : Type) where
  root : V
  parent : V → V
  height : V → Nat
  root_zero : height root = 0
  zero_root : ∀ v, height v = 0 → v = root
  lower : ∀ v, v ≠ root → height (parent v) + 1 = height v

def Rooted.Adj {V : Type} (t : Rooted V) (v w : V) :=
  (v ≠ t.root ∧ t.parent v=w) ∨ (w ≠ t.root ∧ t.parent w=v)

structure Action (G V : Type) [GroupLaw G] (t : Rooted V) where
  act : G → V → V
  unit : ∀ v, act GroupLaw.one v = v
  mul : ∀ g h v, act (GroupLaw.mul g h) v = act g (act h v)
  edge : ∀ g {v w}, t.Adj v w → t.Adj (act g v) (act g w)

def VertexFree {G V : Type} [GroupLaw G] {t : Rooted V} (a : Action G V t) :=
  ∀ g v, a.act g v = v → g = GroupLaw.one

def NoInversion {G V : Type} [GroupLaw G] {t : Rooted V} (a : Action G V t) :=
  ∀ g v w, t.Adj v w → a.act g v=w → a.act g w ≠ v

def FiniteOrbits {G V : Type} [GroupLaw G] {t : Rooted V} (a : Action G V t) :=
  ∃ vs : List V, ∀ x, ∃ v ∈ vs, ∃ g, a.act g v=x

def FiniteStabilizers {G V : Type} [GroupLaw G] {t : Rooted V} (a : Action G V t) :=
  ∀ v, ∃ gs : List G, ∀ g, a.act g v=v → g ∈ gs

end MullerSchupp.GroupTree
