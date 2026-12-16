import WNExchangeFocused
import WNExchangePackedTree

/-! Put the physical cells (including their intervening unmarked grammar
letters) into the exact indexed payload API of the heavy grammar grid. -/
namespace WellNestedWordProblem.Exchange.PackedGrid
open WellNestedWordProblem.MarkedExchange (pieces slots)
open WellNestedWordProblem.ThreeTree.Grammar (Context holes)
open WellNestedWordProblem.Exchange.PackedTree (pack fill widths marked_word)
open WellNestedWordProblem.Exchange.Cells (markCell)
variable {I K A T G : Type} [Group G]

def indexed [DecidableEq K] (keys : List K) (chunks : List (List T)) (k : K) := chunks[keys.idxOf k]?.getD []

omit [Group G] in
theorem recover [DecidableEq K] (keys : List K) (chunks : List (List T)) (nd : keys.Nodup)
    (sz : chunks.length=keys.length) : keys.map (indexed keys chunks)=chunks := by
  apply List.ext_getElem
  · simpa using sz.symm
  · intro i hi hc
    simp only [List.getElem_map,indexed,nd.idxOf_getElem i (by simpa using hi),List.getElem?_eq_getElem hc,Option.getD_some]

omit [Group G] in
theorem same_width [DecidableEq K] (keys : List K) (a b : List (List T)) (k : K)
    (len : a.map List.length = b.map List.length) : (indexed keys a k).length=(indexed keys b k).length := by
  have eq := congrArg (fun cs : List Nat => cs[keys.idxOf k]?) len
  simp only [List.getElem?_map] at eq
  cases ha : a[keys.idxOf k]? <;> cases hb : b[keys.idxOf k]? <;> simp_all [indexed]

/-- These payloads have the right widths even on unused keys. In grid order
they reproduce every word exactly after the grammar marks are inserted. -/
theorem prepare [DecidableEq K] (keys : List K) (nd : keys.Nodup) (ne : keys ≠ []) (ctx : Context A)
    (count : (holes ctx).length=keys.length) (e : T→G) (mark : T) (one : e mark=1)
    (literal : I→A→List T) (cells : I→Nat→List T)
    (fixed : ∀ x y a, (literal x a).length=(literal y a).length)
    (sized : ∀ x y j, (cells x j).length=(cells y j).length) :
    ∃ payload : I→K→List T, (∀ x, keys.map (payload x)=pack (literal x) (cells x) (pieces ctx)) ∧
      (∀ x y k, (payload x k).length=(payload y k).length) ∧
      ∀ x, WellNestedWordProblem.Exchange.Word.value e ((keys.flatMap (fun k => markCell mark (payload x k))).map Prod.fst) =
        WellNestedWordProblem.Exchange.Word.value e (fill (literal x) (cells x) ctx) := by
  let chunks (x : I) := pack (literal x) (cells x) (pieces ctx)
  have number : (pieces ctx).afters.length=keys.length := by simpa only [←slots,List.length_map] using count
  have notEmpty : (pieces ctx).afters≠[] := by
    intro eq; apply ne; apply List.eq_nil_of_length_eq_zero; simpa [eq] using number.symm
  have len (x) : (chunks x).length=keys.length := by
    cases eq : (pieces ctx).afters with
    | nil => exact False.elim (notEmpty eq)
    | cons a as => simpa [chunks,pack,eq] using (show (pieces ctx).afters.length=keys.length from number)
  let payload (x : I) := indexed keys (chunks x)
  have shape (x) := recover keys (chunks x) nd (len x)
  refine ⟨payload,shape,fun x y k => same_width _ _ _ _ (widths _ _ _ _ _ (fixed x y) (sized x y)),?_⟩
  intro x
  have words : keys.flatMap (fun k => markCell mark (payload x k)) = (chunks x).flatMap (markCell mark) := by
    rw [←shape x]; simp [List.flatMap_map,payload]
  rw [words]; exact marked_word e mark one _ _ ctx notEmpty

#print axioms prepare
end WellNestedWordProblem.Exchange.PackedGrid
