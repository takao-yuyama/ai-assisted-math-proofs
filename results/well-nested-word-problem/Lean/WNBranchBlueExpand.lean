import WNBranchAllSiblings
import WNBranchBlueStep

/-! The tuple read in the one-sibling argument is precisely the tuple of
group values obtained from the original grammar's exterior words. -/
namespace WellNestedWordProblem.OrderedBranch.Circular
open WellNestedMCFG WNPlane.Contexts
open WellNestedWordProblem.PathCoefficients
variable {T N G : Type} [Group G]

def packed (ev : T→G) (args : List (Tuple T)) (a : ℕ) : Symbol T→List G⊕ℕ
  | .inl t => .inl [ev t]
  | .inr (i,j) => if i=a then .inr j else .inl (((args.getD i []).getD j []).map ev)

private theorem visible_pack (ev : T→G) (args : List (Tuple T)) (a : ℕ) (s : Symbol T) :
    Sum.map List.prod id (packed ev args a s)=visible ev args a s := by
  cases s with
  | inl t => simp [packed,visible]
  | inr q => rcases q with ⟨i,j⟩; by_cases h : i=a <;> simp [packed,visible,atomValue,evalSymbol,h]

private theorem emit_pack (ev : T→G) (a : ℕ) (args : List (Tuple T)) (s : Symbol T) :
    (emit a args s).map (Sum.map ev id)=readSymbol id (packed ev args a s) := by
  cases s with
  | inl t => rfl
  | inr q => rcases q with ⟨i,j⟩; by_cases h : i=a <;>
      simp [emit,packed,h,readSymbol,expand,List.map_map,Function.comp_def]

private theorem scope_layer (O : Tuple (T⊕ℕ)) (p : Rule T N) (a : ℕ) (args : List (Tuple T)) :
    (compose O (layer p a args)).flatten=(scope O p).flatMap (emit a args) := by
  unfold scope compose mapWords
  rw [MCFG.Regroup.flatten_map_flatMap,List.flatMap_assoc]
  congr 1
  funext s
  cases s with
  | inl t => rfl
  | inr j => exact WNPlane.getD_map (List.flatMap (emit a args)) p.terms j []

private theorem circle_letters (ev : T→G) (w : List (T⊕ℕ)) :
    circleValue (w.map (Sum.map ev id))=(circle w).map (fun p => (p.1,(p.2.map ev).prod)) := by
  have eq : w.map (Sum.map ev id)=w.flatMap (readSymbol (fun t => [ev t])) := by
    induction w with | nil => rfl | cons s w ih => cases s <;> exact congrArg (_::·) ih
  rw [eq]
  unfold circleValue
  rw [circle_read,List.map_map]
  apply List.map_congr_left
  intro p _
  simp [readPair,valPair,Function.comp_def,List.flatMap_def]

theorem exterior_values (ev : T→G) (O : Tuple (T⊕ℕ)) (p : Rule T N) (a : ℕ) (args : List (Tuple T)) :
    (exterior (compose O (layer p a args))).map (fun w => (w.map ev).prod)=
      (circleValue ((scope O p).map (visible ev args a))).map Prod.snd := by
  let w := (compose O (layer p a args)).flatten
  have linear : w.map (Sum.map ev id)=
      ((scope O p).map (packed ev args a)).flatMap (readSymbol id) := by
    dsimp only [w]; rw [scope_layer,List.map_flatMap,List.flatMap_map]
    congr 1
    exact funext (emit_pack ev a args)
  have collapse := read_compact ((scope O p).map (packed ev args a))
  rw [←linear,List.map_map] at collapse
  have same : (Sum.map List.prod id) ∘ packed ev args a=visible ev args a := funext (visible_pack ev args a)
  rw [same,circle_letters] at collapse
  simpa only [exterior,List.map_map,Function.comp_def,w] using congrArg (List.map Prod.snd) collapse

theorem fixed_exterior {Γ : Grammar T N} (wn : Γ.WellNested) {p : Rule T N} (rule : p∈Γ.rules)
    {O} (ctx : Branch Γ p.head O) (ev : T→G) (unit : ∀w∈Γ.language,(w.map ev).prod=1)
    (a : ℕ) (u v : List (Tuple T)) (hu : List.Forall₂ Γ.Derives p.body u) (hv : List.Forall₂ Γ.Derives p.body v)
    (k : ℕ) :
    Branch.values ev k (exterior (compose O (layer p a u)))=Branch.values ev k (exterior (compose O (layer p a v))) := by
  let f (w : List T) := (w.map ev).prod
  have eq := (exterior_values ev O p a u).trans
    ((congrArg (List.map Prod.snd) (fixed_values wn rule ctx ev unit a u v hu hv)).trans (exterior_values ev O p a v).symm)
  funext i
  have h := congrArg (fun l : List G => l.getD i (f [])) eq
  simpa only [WNPlane.getD_map,f,Branch.values] using h

#print axioms fixed_exterior
end WellNestedWordProblem.OrderedBranch.Circular
