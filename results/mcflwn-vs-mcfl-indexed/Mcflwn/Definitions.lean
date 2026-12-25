import WellNestedMCFG.Grammar
import Marsh.Aho1968
import Edt0lWordProblem.Definitions

namespace Mcflwn

open WellNestedMCFG

/-- The dimension bounds the number of components of each nonterminal. -/
def IsMCFLOfFanout {α : Type} (m : ℕ) (L : Set (List α)) : Prop :=
  ∃ n, ∃ G : Grammar α (Fin (n+1)), (∀ A, G.arity A ≤ m) ∧ G.language = L

def IsMCFL {α : Type} (L : Set (List α)) : Prop := ∃ m, IsMCFLOfFanout m L

/-- Aho's indexed grammars, with a finite alphabet of flags and empty initial stack. -/
def IsIndexed {α : Type} (L : Set (List α)) : Prop :=
  ∃ (N F : Type) (_ : Finite N) (_ : Finite F) (H : Marsh.Aho1968.Tables N F α),
    ∀ w, w ∈ L ↔ Marsh.Aho1968.Generates H.rules H.start [] w

def IsEDT0L {α : Type} (L : Set (List α)) : Prop :=
  Edt0lWordProblem.IsEDT0L {w | w ∈ L}

end Mcflwn
