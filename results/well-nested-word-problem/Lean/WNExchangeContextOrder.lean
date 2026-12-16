import WNExchangeSpelledExpansion
import WNExchangeWordFrames

/-! The order and sign of every hole in the physical root word are
determined before group data are sampled. Its literal frames work for
arbitrary independent choices of the values of different full rows. -/
namespace WellNestedWordProblem.Exchange.ContextOrder
open WellNestedWordProblem.Exchange.TreeWord WellNestedWordProblem.Exchange.RowOrder WellNestedWordProblem.Exchange.SpelledExpansion WellNestedWordProblem.Exchange.Expand WellNestedWordProblem.Exchange.Minority
open WellNestedWordProblem.Exchange.Mixed (signed)
open WellNestedWordProblem.ThreeTree.Grammar (Context holes)
open WellNestedWordProblem.Exchange.PackedTree (fill)
variable {I C T G : Type} [Group G] {d : Nat}

def stem (cols : List C) (code : I→Bool→C→Nat) (w : Word (Slot d I)) := w.flatMap (piece cols code)

private theorem holes_piece (cols : List C) (code : I→Bool→C→Nat) (p : Slot d I×Bool) :
    holes (piece cols code p)=(rowPart p).flatMap (fun q => (order q.2 cols).map (code q.1 q.2)) := by
  rcases p with ⟨p,b⟩; cases p <;> simp [holes,piece,rowPart,List.filterMap_map]

theorem holes_stem (cols : List C) (code : I→Bool→C→Nat) (w : Word (Slot d I)) :
    holes (stem cols code w)=(occurrences w).flatMap (fun q => (order q.2 cols).map (code q.1 q.2)) := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    change holes (piece cols code p++stem cols code w)=_
    have add (u v : Context (Fixed d I)) : holes (u++v)=holes u++holes v := by simp [holes]
    rw [add,holes_piece,ih]; simp [occurrences,List.flatMap_assoc]

theorem oriented [DecidableEq I] (ps : List (I×Bool)) (uniq : (ps.map Prod.fst).Nodup) :
    ∃ s : I→Bool, ∀p∈ps,s p.1=p.2 := by
  induction ps with
  | nil => exact ⟨fun _ => true,by simp⟩
  | cons q qs ih =>
    have ⟨fresh,nd⟩ := List.nodup_cons.mp uniq
    obtain ⟨sg,spec⟩ := ih nd
    refine ⟨fun i => if i=q.1 then q.2 else sg i,?_⟩
    intro p hp; rcases List.mem_cons.mp hp with rfl | tail
    · simp
    · have ne : p.1≠q.1 := fun eq => fresh (eq ▸ List.mem_map_of_mem tail)
      simp [ne,spec p tail]

theorem order_holes [DecidableEq I] (w : Word (Slot d I)) (uniq : (rows w).Nodup) :
    ∃ sg : I→Bool, ∀ (cols : List C) (code : I→Bool→C→Nat),
      holes (stem cols code w)=(WellNestedWordProblem.Exchange.Cells.route (rows w) (fun r => order (sg r) cols)).map (fun k => code k.1 (sg k.1) k.2) := by
  obtain ⟨sg,hs⟩ := oriented (occurrences w) uniq
  refine ⟨sg,?_⟩
  intro cols code
  rw [holes_stem]
  simp only [WellNestedWordProblem.Exchange.Cells.route,rows,List.map_flatMap,List.flatMap_map]
  apply List.flatMap_congr
  intro p hp
  simp [hs p hp,List.map_map,Function.comp_def]

theorem evaluate_rows (e : T→G) (cols : List C) (g : I→C→G) (code : I→Bool→C→Nat) (cells : Nat→List T)
    (ops : List (Fin d)→Op d G) (tree : Tree d I) (spelling : Slot d I×Bool→List T)
    (tags : ∀ p, (∀ i,p.1≠Slot.row i) → WellNestedWordProblem.Exchange.Word.value e (spelling p)=signed p.2
      (supply ops (fun i => (cols.map (g i)).prod) p.1))
    (values : ∀ i b c, c∈cols → WellNestedWordProblem.Exchange.Word.value e (cells (code i b c))=signed b (g i c)) :
    WellNestedWordProblem.Exchange.Word.value e (fill (constants spelling []) cells (stem cols code (emit (fun p => (ops p).sign) tree))) =
      evaluate ops (fun i => (cols.map (g i)).prod) tree := by
  let spelled p := fill (constants spelling []) cells (piece cols code p)
  have all (p) : WellNestedWordProblem.Exchange.Word.value e (spelled p)=signed p.2 (supply ops (fun i => (cols.map (g i)).prod) p.1) := by
    rcases p with ⟨p,b⟩
    cases p with
    | row i => exact reads_row e cols (g i) code cells spelling [] i b (values i b)
    | left a | right a | coefficient a j =>
      simpa [spelled,fill,piece,constants] using tags _ (fun i he => by cases he)
  simpa [fill,stem,spelled,List.flatMap_assoc] using WellNestedWordProblem.Exchange.PackedTree.evaluated e ops
    (fun i => (cols.map (g i)).prod) tree spelled all

#print axioms order_holes
#print axioms evaluate_rows
end WellNestedWordProblem.Exchange.ContextOrder
