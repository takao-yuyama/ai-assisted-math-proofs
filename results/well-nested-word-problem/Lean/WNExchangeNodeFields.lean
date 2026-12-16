import WNExchangeAddress
import Mathlib.Data.Fintype.OfMap

/-! The independent left/right auxiliary pairs are indexed by all internal
node addresses of the chosen finite expansion and can be resampled at the
actual node selected by the grammar. -/
namespace WellNestedWordProblem.Exchange.NodeFields
open WellNestedWordProblem.Exchange.Minority WellNestedWordProblem.Exchange.Address
variable {d : Nat} {I X : Type}

def nodes : Tree d I→List (List (Fin d))
  | .leaf _ => []
  | .node f => [] :: (List.finRange d).flatMap (fun j => (nodes (f j)).map (j::·))

theorem present {path : List (Fin d)} {kids : Fin d→Tree d I} {t : Tree d I} (here : At path (.node kids) t) :
    path∈nodes t := by
  generalize hv : Tree.node kids=v at here
  induction here with
  | here => cases hv; simp [nodes]
  | down j _ ih => exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr
      ⟨j,List.mem_finRange _,List.mem_map.mpr ⟨_,ih hv,rfl⟩⟩)

theorem unique (t : Tree d I) : (nodes t).Nodup := by
  induction t with
  | leaf => simp [nodes]
  | node f ih =>
    apply List.nodup_cons.mpr
    constructor
    · intro bad
      obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp bad
      obtain ⟨_,_,h⟩ := List.mem_map.mp hj
      cases h
    · apply List.nodup_flatMap.mpr
      constructor
      · intro j _; exact (ih j).map (fun _ _ h => (List.cons.inj h).2)
      · apply (List.nodup_finRange _).imp
        intro a b ne p hp hq
        obtain ⟨x,_,eq⟩ := List.mem_map.mp hp
        obtain ⟨y,_,eq'⟩ := List.mem_map.mp hq
        exact ne (List.cons.inj (eq.trans eq'.symm)).1

abbrev Address (t : Tree d I) := {p // p∈nodes t}
instance instFintypeAddress (t : Tree d I) : Fintype (Address t) := Fintype.ofFinset (nodes t).toFinset (fun _ => List.mem_toFinset)

def lookup (t : Tree d I) (a : Address t→X) (default_ : X) (p : List (Fin d)) :=
  if hit : p∈nodes t then a ⟨p,hit⟩ else default_

/-- Reading from a pair field split at one distinguished address changes
only the data of that exact address. -/
theorem elsewhere (t : Tree d I) (at_ : Address t) (rest : {p : Address t // p≠at_}→X) (x y default_ : X)
    (q : List (Fin d)) (ne : q≠at_.1) :
    lookup t ((Equiv.funSplitAt at_ X).symm (x,rest)) default_ q =
    lookup t ((Equiv.funSplitAt at_ X).symm (y,rest)) default_ q := by
  by_cases hit : q∈nodes t
  · have no : (⟨q,hit⟩ : Address t)≠at_ := fun e => ne (congrArg Subtype.val e)
    simp [lookup,hit,Equiv.funSplitAt,Equiv.piSplitAt,no]
  · simp [lookup,hit]

theorem selected (t : Tree d I) (at_ : Address t) (rest : {p : Address t // p≠at_}→X) (x default_ : X) :
    lookup t ((Equiv.funSplitAt at_ X).symm (x,rest)) default_ at_.1=x := by
  simp [lookup,at_.2,Equiv.funSplitAt,Equiv.piSplitAt]

#print axioms present
#print axioms elsewhere
end WellNestedWordProblem.Exchange.NodeFields
