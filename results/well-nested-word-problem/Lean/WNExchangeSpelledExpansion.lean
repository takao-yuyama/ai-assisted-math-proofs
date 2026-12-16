import WNExchangeRowOrder
import WNExchangeExpansionTest
import WNExchangePackedTree

/-! The signed comparison word as a literal grammar context. Column
spellings in inverse rows are read in reverse order with inverse values.
The unexpanded occurrences form one unmarked exterior spelling. -/
namespace WellNestedWordProblem.Exchange.SpelledExpansion
open WellNestedWordProblem.Exchange.TreeWord WellNestedWordProblem.Exchange.RowOrder WellNestedWordProblem.Exchange.ExpansionTest WellNestedWordProblem.Exchange.Minority WellNestedWordProblem.Exchange.Expand
open WellNestedWordProblem.ThreeTree.Grammar (Context holes)
open WellNestedWordProblem.Exchange.PackedTree (fill)
open WellNestedWordProblem.Exchange.Mixed (signed)
variable {I G T C : Type} [Group G] {d : Nat}

abbrev Fixed (d : Nat) (I : Type) := Option (Slot d I × Bool)

def piece (cols : List C) (code : I→Bool→C→Nat) (p : Slot d I×Bool) : Context (Fixed d I) :=
  match p.1 with
  | .row i => (order p.2 cols).map (fun c => .inr (code i p.2 c))
  | _ => [.inl (some p)]

def context (cols : List C) (code : I→Bool→C→Nat) (w : Word (Slot d I)) : Context (Fixed d I) :=
  w.flatMap (piece cols code) ++ [.inl none]

theorem count (cols : List C) (code : I→Bool→C→Nat) (w : Word (Slot d I)) :
    (holes (context cols code w)).length=(rows w).length*cols.length := by
  have each (p : Slot d I × Bool) : (holes (piece cols code p)).length=(rowPart p).length*cols.length := by
    rcases p with ⟨p,b⟩
    cases p <;> cases b <;> simp [piece,order,holes,List.filterMap_map,rowPart]
  have concat (u v : Context (Fixed d I)) : holes (u++v)=holes u++holes v := by simp [holes]
  induction w with
  | nil => simp [holes,context,rows,occurrences]
  | cons p w ih =>
    change (holes (piece cols code p ++ w.flatMap (piece cols code) ++ [.inl none])).length=_
    rw [List.append_assoc,concat,List.length_append,each]
    change _+(holes (context cols code w)).length=_
    rw [ih]; simp [rows,occurrences,Nat.add_mul]

def constants (spelling : Slot d I×Bool→List T) (tail : List T) : Fixed d I→List T
  | none => tail
  | some p => spelling p

theorem reads_row (e : T→G) (cols : List C) (g : C→G) (code : I→Bool→C→Nat) (cells : Nat→List T)
    (spelling : Slot d I×Bool→List T) (tail : List T) (i : I) (b : Bool)
    (reads : ∀ c∈cols, WellNestedWordProblem.Exchange.Word.value e (cells (code i b c))=signed b (g c)) :
    WellNestedWordProblem.Exchange.Word.value e (fill (constants spelling tail) cells (piece cols code (.row i,b))) =
      signed b ((cols.map g).prod) := by
  have fold (ls : List C) : WellNestedWordProblem.Exchange.Word.value e ((ls.map (fun c => Sum.inr (code i b c))).flatMap
      (fun z : Sum (Fixed d I) Nat => z.elim (constants spelling tail) cells)) =
      (ls.map (fun c => WellNestedWordProblem.Exchange.Word.value e (cells (code i b c)))).prod := by
    induction ls with
    | nil => rfl
    | cons c cs ih => simpa [WellNestedWordProblem.Exchange.Word.value,mul_assoc] using congrArg ((WellNestedWordProblem.Exchange.Word.value e (cells (code i b c)))*·) ih
  change WellNestedWordProblem.Exchange.Word.value e (((order b cols).map _).flatMap _)=_
  rw [fold,List.map_congr_left (fun c hc => reads c (by cases b <;> simpa [order] using hc))]
  cases b
  · exact WellNestedWordProblem.Exchange.Word.reversed_incoming cols g
  · rfl

theorem evaluate_context (e : T→G) (cols : List C) (g : C→G) (code : I→Bool→C→Nat) (cells : Nat→List T)
    (o : List (Fin d)→Op d G) (tree : Tree d I) (spelling : Slot d I×Bool→List T) (tail : List T)
    (tags : ∀ p, (∀ i, p.1≠Slot.row i) → WellNestedWordProblem.Exchange.Word.value e (spelling p)=signed p.2 (supply o (fun _ => (cols.map g).prod) p.1))
    (values : ∀ i b c, c∈cols → WellNestedWordProblem.Exchange.Word.value e (cells (code i b c))=signed b (g c)) :
    WellNestedWordProblem.Exchange.Word.value e (fill (constants spelling tail) cells
      (context cols code (emit (fun p => (o p).sign) tree))) =
      evaluate o (fun _ => (cols.map g).prod) tree * WellNestedWordProblem.Exchange.Word.value e tail := by
  let spelled p := fill (constants spelling tail) cells (piece cols code p)
  have all (p) : WellNestedWordProblem.Exchange.Word.value e (spelled p)=signed p.2 (supply o (fun _ => (cols.map g).prod) p.1) := by
    rcases p with ⟨p,b⟩
    cases p with
    | row i => exact reads_row e cols g code cells spelling tail i b (values i b)
    | left a | right a | coefficient a j =>
      simpa [spelled,fill,piece,constants] using tags _ (fun i he => by cases he)
  have group := WellNestedWordProblem.Exchange.PackedTree.evaluated e o (fun _ => (cols.map g).prod) tree spelled all
  simpa [fill,context,List.flatMap_assoc,constants,spelled] using congrArg (·*WellNestedWordProblem.Exchange.Word.value e tail) group

#print axioms count
#print axioms evaluate_context
end WellNestedWordProblem.Exchange.SpelledExpansion
