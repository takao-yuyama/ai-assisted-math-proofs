import WNExchangeTreeWord
import WNExchangeFourWord

/-! Rendering an expanded word in the grammar alphabet. Extra letters in
the gaps between the chosen root's cells are included in adjacent packed
cells. One identity-valued marker per cell preserves the group value. -/
namespace WellNestedWordProblem.Exchange.PackedTree
open WellNestedWordProblem.Exchange.TreeWord WellNestedWordProblem.Exchange.Minority WellNestedWordProblem.Exchange.Expand
open WellNestedWordProblem.MarkedExchange (ContextGaps pieces write write_pieces)
open WellNestedWordProblem.ThreeTree.Grammar (Context plug)
open WellNestedWordProblem.Exchange.Cells (markCell)
variable {I T G A B : Type} {d : Nat} [Group G]

theorem evaluated (e : T→G) (o : List (Fin d) → Op d G) (row : I→G) (t : Tree d I)
    (spell : Slot d I × Bool → List T)
    (reads : ∀ p, WellNestedWordProblem.Exchange.Word.value e (spell p) = WellNestedWordProblem.Exchange.Mixed.signed p.2 (supply o row p.1)) :
    WellNestedWordProblem.Exchange.Word.value e ((emit (fun path => (o path).sign) t).flatMap spell) = evaluate o row t := by
  rw [←expanded o row t]
  generalize emit (fun path => (o path).sign) t = u
  induction u with
  | nil => rfl
  | cons p u ih => simp [reads,ih,WellNestedWordProblem.Exchange.TreeWord.value] at *

/-- The first cell also contains the fixed prefix. All later cells contain
their variable spelling followed by the fixed span ending at the next cell. -/
def pack (fixed : A→List T) (cells : Nat→List T) (g : ContextGaps A) : List (List T) :=
  let chunk (p : Nat × List A) := cells p.1 ++ p.2.flatMap fixed
  match g.afters with
  | [] => []
  | p::ps => (g.front.flatMap fixed ++ chunk p) :: ps.map chunk

def fill (fixed : A→List T) (cells : Nat→List T) (c : Context A) : List T :=
  c.flatMap (fun t => t.elim fixed cells)

private theorem raw (fixed : A→List T) (cells : Nat→List T) (c : Context A) :
    fill fixed cells c = (pieces c).front.flatMap fixed ++ (pieces c).afters.flatMap
      (fun p => cells p.1 ++ p.2.flatMap fixed) := by
  induction c with
  | nil => rfl
  | cons a c ih =>
    cases a <;> simp [fill,pieces,List.append_assoc] at ih ⊢ <;> exact ih

theorem packed_word (fixed : A→List T) (cells : Nat→List T) (c : Context A)
    (marked : (pieces c).afters ≠ []) : (pack fixed cells (pieces c)).flatten = fill fixed cells c := by
  rw [raw]
  cases eq : (pieces c).afters with
  | nil => contradiction
  | cons p ps => simp [pack,eq,List.flatMap_def,List.append_assoc]

theorem marked_word (e : T→G) (mark : T) (one : e mark=1) (fixed : A→List T) (cells : Nat→List T)
    (c : Context A) (marked : (pieces c).afters ≠ []) :
    WellNestedWordProblem.Exchange.Word.value e (((pack fixed cells (pieces c)).flatMap (markCell mark)).map Prod.fst) =
    WellNestedWordProblem.Exchange.Word.value e (fill fixed cells c) := by
  rw [←packed_word fixed cells c marked]
  generalize pack fixed cells (pieces c) = chunks
  induction chunks with
  | nil => rfl
  | cons a rest ih => simpa [markCell,WellNestedWordProblem.Exchange.Word.value,one,Function.comp_def] using
      (congrArg (fun q : G => WellNestedWordProblem.Exchange.Word.value e a * q) ih)

/-- If the same occurrence is packed in two samples, matching sizes of their
constituent spellings give the exact equality of cell lengths in the grammar
grid interface. -/
theorem widths (fixed fix' : A→List T) (cells cells' : Nat→List T) (g : ContextGaps A)
    (hf : ∀ a, (fixed a).length=(fix' a).length) (hc : ∀ j,(cells j).length=(cells' j).length) :
    (pack fixed cells g).map List.length = (pack fix' cells' g).map List.length := by
  have agree (xs : List A) : (xs.flatMap fixed).length=(xs.flatMap fix').length := by
    simp [List.length_flatMap,hf]
  cases h : g.afters with
  | nil => simp [pack,h]
  | cons p ps => simp [pack,h,agree,hc,Function.comp_def]

#print axioms marked_word
#print axioms evaluated
end WellNestedWordProblem.Exchange.PackedTree
