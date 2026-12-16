import WNExchangePackedGrid

/-! Put the fixed terminals in the gaps of an actual source context on
their neighboring named cells, independently of every sample spelling. -/
namespace WellNestedWordProblem.Exchange.WordFrames
open WellNestedWordProblem.MarkedExchange (ContextGaps pieces slots)
open WellNestedWordProblem.ThreeTree.Grammar (Context holes)
open WellNestedWordProblem.Exchange.PackedTree (fill)
open WellNestedWordProblem.Exchange.PackedGrid (indexed recover)
variable {K A T : Type}

theorem expand (t : Context A) (lit : A→List T) (data : Nat→List T) :
    fill lit data t=(pieces t).front.flatMap lit ++ (pieces t).afters.flatMap (fun p => data p.1 ++ p.2.flatMap lit) := by
  induction t with
  | nil => rfl
  | cons z t ih => cases z <;> simpa [fill,pieces,List.append_assoc] using ih

theorem names [DecidableEq K] (keys : List K) (nd : keys.Nodup) (code : K→Nat) (slots : List (Nat×List A))
    (order : slots.map Prod.fst=keys.map code) :
    ∃ gap : K→List A, keys.map (fun k => (code k,gap k))=slots := by
  have len : slots.length=keys.length := by simpa using congrArg List.length order
  let g := indexed keys (slots.map Prod.snd)
  have laid : keys.map g=slots.map Prod.snd := recover keys _ nd (by simpa using len)
  refine ⟨g,?_⟩
  have zipmap {X Y Z : Type} (ls : List X) (a : X→Y) (b : X→Z) :
      (ls.map a).zip (ls.map b)=ls.map (fun k => (a k,b k)) := by
    induction ls with
    | nil => rfl
    | cons k ks ih => simpa [List.zip,List.zipWith] using congrArg (List.cons (a k,b k)) ih
  rw [←zipmap,←order,laid,zipmap]
  simp

theorem frames [DecidableEq K] (keys : List K) (nd : keys.Nodup) (ne : keys≠[]) (code : K→Nat) (ctx : Context A)
    (order : holes ctx=keys.map code) :
    ∃ (before after_ : K→List A), ∀ (T : Type) (lit : A→List T) (data : Nat→List T),
    fill lit data ctx=keys.flatMap (fun k => (before k).flatMap lit ++ data (code k) ++ (after_ k).flatMap lit) := by
  obtain ⟨gap,eq⟩ := names keys nd code (pieces ctx).afters ((slots ctx).trans order)
  cases keys with
  | nil => contradiction
  | cons k ks =>
    let before (j : K) := if j=k then (pieces ctx).front else []
    refine ⟨before,gap,?_⟩
    intro T lit data
    rw [expand,←eq]
    simp only [List.map_cons,List.flatMap_cons,List.flatMap_map]
    simp [before,List.append_assoc]
    apply List.flatMap_congr
    intro j hj
    have h : j≠k := fun a => (List.nodup_cons.mp nd).1 (a ▸ hj)
    simp [h]

#print axioms frames
end WellNestedWordProblem.Exchange.WordFrames
