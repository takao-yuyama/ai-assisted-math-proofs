import WNExchangeBound
import WNExchangeBipartition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-! The double alternating grid for two independent group elements. -/
namespace WellNestedWordProblem.Exchange.Commuting
open WellNestedWordProblem.Exchange.Cells WellNestedWordProblem.Exchange.Sample WellNestedWordProblem.Exchange.Word WellNestedWordProblem.Exchange.Bipartition
open WellNestedWordProblem.Exchange.Probability WellNestedWordProblem.Exchange.Box
variable {s m : Nat} {U T G : Type} [Group G]

def left (j : Edge s m) := j.1.val % 2 = 0
instance instDecidablePredEdgeLeft : DecidablePred (@left s m) := fun j => inferInstanceAs (Decidable (j.1.val % 2 = 0))

def edges (v : U → G) (z : Edge s m → U) : Nat → Fin m → G
  | 0, _ => 1
  | i+1,c => if h : i < s then v (z (⟨i,h⟩,c)) else 1

private theorem incValue (e : T → G) (pos neg : U → List T) (rev : ∀ a, value e (neg a) = (value e (pos a))⁻¹)
    (z : Edge s m → U) (r : Fin (s+1)) (c : Fin m) :
    value e (spelling neg z (incoming r) c) = (edges (fun a => value e (pos a)) z r.val c)⁻¹ := by
  induction r using Fin.cases with
  | zero => simp [spelling,incoming,edges,value]
  | succ r => simp [incoming,spelling,edges,r.isLt,rev]

private theorem outValue (e : T → G) (pos : U → List T)
    (z : Edge s m → U) (r : Fin (s+1)) (c : Fin m) :
    value e (spelling pos z (outgoing r) c) = edges (fun a => value e (pos a)) z (r.val+1) c := by
  induction r using Fin.lastCases with
  | last => simp [spelling,outgoing,edges,value]
  | cast r => simp [outgoing,spelling,edges,r.isLt]

private theorem adjacent (v : U → G) (z : Edge s m → U)
    (comm : Good left (fun x y => Commute (v x) (v y)) z)
    (r : Nat) (j k : Fin m) : Commute (edges v z (r+1) j) (edges v z r k) := by
  cases r with
  | zero => simp [edges]
  | succ r =>
    by_cases h : r+1 < s
    · have hr : r<s := by omega
      simp only [edges,h,hr,dite_eq_left]
      by_cases p : r%2=0
      · exact (comm ⟨(⟨r,hr⟩,k),p⟩ ⟨(⟨r+1,h⟩,j),by change ¬(r+1)%2=0; omega⟩).symm
      · exact comm ⟨(⟨r+1,h⟩,j),by change (r+1)%2=0; omega⟩ ⟨(⟨r,hr⟩,k),p⟩
    · simp [edges,h]

def order (m : Nat) (r : Fin (s+1)) := snakeOrder (List.finRange m) r.val

theorem order_perm (r : Fin (s+1)) : (order m r).Perm (List.finRange m) := by
  have h (n : Nat) : (snakeOrder (List.finRange m) n).Perm (List.finRange m) := by
    induction n with
    | zero => exact List.Perm.refl _
    | succ n ih => exact (List.reverse_perm _).trans ih
  exact h _

def word (mark : T) (pos neg : U → List T) (z : Edge s m → U) :=
  (route (List.finRange (s+1)) (order m)).flatMap (fun p => markCell mark (payload pos neg z p))

theorem accepted (e : T → G) (mark : T) (hm : e mark = 1) (pos neg : U → List T)
    (rev : ∀ a, value e (neg a) = (value e (pos a))⁻¹) (z : Edge s m → U)
    (good : Good left (fun x y => Commute (value e (pos x)) (value e (pos y))) z) :
    value e ((word mark pos neg z).map Prod.fst) = 1 := by
  let f (i : Nat) (c : Fin m) := if h : i<s+1 then (markCell mark (payload pos neg z (⟨i,h⟩,c))).map Prod.fst else []
  let v (a : U) := value e (pos a)
  have spellingOK (i : Nat) (h : i<s+1) (c : Fin m) :
      value e (f i c) = (edges v z i c)⁻¹ * edges v z (i+1) c := by
    have a := incValue e pos neg rev z ⟨i,h⟩ c
    have b := outValue e pos z ⟨i,h⟩ c
    have proj (a : List T) : (markCell mark a).map Prod.fst = mark::a := by
      simp [markCell,List.map_map,Function.comp_def]
    simp only [f,h,↓reduceDIte,proj,payload]
    simpa [value,hm,List.prod_append,v] using congrArg₂ (·*·) a b
  have main := snake_accepted e (List.finRange m) (s+1) (edges v z) f
    (fun i h c _ => spellingOK i h c) (fun i _ j _ k _ => adjacent v z good i j k)
    (fun _ => rfl) (fun c => by simp [edges])
  have enumerated : (List.finRange (s+1)).map Fin.val = List.range (s+1) := by
    apply List.ext_getElem <;> simp
  rw [←enumerated,List.flatMap_map] at main
  have rows : ∀ r : Fin (s+1), ∀ c : Fin m, f r.val c =
      (markCell mark (payload pos neg z (r,c))).map Prod.fst := by
    intro r c; simp [f,r.isLt]
  have fr (r : Fin (s+1)) : f r.val = fun c => (markCell mark (payload pos neg z (r,c))).map Prod.fst := funext (rows r)
  simpa [word,route,order,fr,List.map_flatMap,List.flatMap_assoc,List.flatMap_map,Function.comp_def] using main

def factor (k D n : Nat) := D*((n+1)*((k+1)*(((k+1)*((n+1)*(n+1))+1)^k)))

private theorem sizes (mark : T) (pos neg : U → List T) (d : Nat)
    (hp : ∀ u, (pos u).length = d) (hn : ∀ u, (neg u).length = d)
    (x y : Edge s m → U) :
    (word mark pos neg x).length = (word mark pos neg y).length ∧
    (word mark pos neg x).length ≤ ((s+1)*m)*(1+2*d) := by
  let keys := route (List.finRange (s+1)) (order m)
  have kl : keys.length = (s+1)*m := by
    simpa [keys] using route_length (List.finRange (s+1)) (@order s m) m
      (fun r => (order_perm r).length_eq.trans List.length_finRange)
  let sz (z : Edge s m → U) (p : Cell s m) := (markCell mark (payload pos neg z p)).length
  have eq (p : Cell s m) : sz x p = sz y p := by
    cases hi : incoming p.1 <;> cases ho : outgoing p.1 <;> simp [sz,markCell,payload,hi,ho,spelling,hp,hn]
  have bound (p : Cell s m) : sz x p ≤ 1+2*d := by
    cases hi : incoming p.1 <;> cases ho : outgoing p.1 <;> simp [sz,markCell,payload,hi,ho,spelling,hp,hn] <;> omega
  simp only [word,List.length_flatMap]
  change WellNestedWordProblem.ThreeTree.nsum keys (sz x) = WellNestedWordProblem.ThreeTree.nsum keys (sz y) ∧ WellNestedWordProblem.ThreeTree.nsum keys (sz x) ≤ _
  refine ⟨WellNestedWordProblem.ThreeTree.Grammar.nsum_eq _ (fun p _ => eq p),?_⟩
  rw [←kl,←WellNestedWordProblem.ThreeTree.nsum_const]
  exact WellNestedWordProblem.ThreeTree.nsum_le _ (fun p _ => bound p)

noncomputable def commTest (v : U → G) (x y : U) : ℝ := by
  classical
  exact if Commute (v x) (v y) then 1 else 0

/-- The probability that two independent group elements commute, raised to a
fixed positive power, is bounded by a grammar polynomial in their spelling
length times the largest atom of either law. The two laws may differ. -/
theorem commuting_probability_of_grid [Finite T] [Nonempty T] (e : T → G)
    (gridLaw : WellNestedWordProblem.Exchange.Cells.GridLaw {w | value e w = 1}) :
    ∃ (power cells k D : Nat), 0 < power ∧
    ∀ (U : Type) [Fintype U] [Nonempty U] (a b : Law U) (mark : T) (pos neg : U → List T)
      (d : Nat) (δ : ℝ),
      e mark = 1 → (∀ z, (pos z).length = d) → (∀ z, (neg z).length = d) →
      Function.Injective (fun z => value e (pos z)) →
      (∀ z, value e (neg z) = (value e (pos z))⁻¹) →
      0 ≤ δ → (∀ x, a.atom x ≤ δ) → (∀ y, b.atom y ≤ δ) →
      let prob := a.avg (fun x => b.avg (commTest (fun z => value e (pos z)) x))
      prob^power ≤ (factor k D (cells*(1+2*d)) : ℝ)*δ := by
  classical
  obtain ⟨k,B,hk,hB,choose⟩ := gridLaw
  let s := 2*k
  let m := 4*(B+1)*k+2
  obtain ⟨k₁,D,grid⟩ := choose s m
  have sn : 2 ≤ s := by dsimp [s]; omega
  have sm : 2 ≤ m := by dsimp [m]; omega
  let L := @left s m
  let power := Fintype.card {j // L j} * Fintype.card {j // ¬L j}
  have lp : Nonempty {j // L j} := ⟨⟨(⟨0,by omega⟩,⟨0,by omega⟩),rfl⟩⟩
  have rp : Nonempty {j // ¬L j} := ⟨⟨(⟨1,by omega⟩,⟨0,by omega⟩),by change ¬1%2=0; decide⟩⟩
  have positive : 0 < power := Nat.mul_pos (Fintype.card_pos_iff.mpr lp) (Fintype.card_pos_iff.mpr rp)
  refine ⟨power,(s+1)*m,k₁,D,positive,?_⟩
  intro U inst inhabited a b mark pos neg d δ hm hp hn inject rev hδ aw bw prob
  let rel (x y : U) := Commute (value e (pos x)) (value e (pos y))
  let A := Finset.univ.filter (Good L rel)
  let wt (j : Edge s m) := if L j then a.atom else b.atom
  let n := (word mark pos neg (fun _ : Edge s m => Classical.choice inhabited)).length
  have exactSize (z : Edge s m → U) : (word mark pos neg z).length = n := (sizes _ _ _ d hp hn z _).1
  have upper := (sizes mark pos neg d hp hn (fun _ : Edge s m => Classical.choice inhabited)
    (fun _ => Classical.choice inhabited)).2
  change n ≤ (s+1)*m*(1+2*d) at upper
  have inner : 2*B*(2*k*(s+1)) < (s+1)*m := by
    have small : 4*B*k < m := by dsimp [m]; nlinarith
    simpa only [show 2*B*(2*k*(s+1)) = (s+1)*(4*B*k) by ring] using Nat.mul_lt_mul_of_pos_left small (Nat.succ_pos s)
  have outer : 2*(2*k*(s+1)) < (s+1)*m := by
    have small : 4*k < m := by dsimp [m]; nlinarith
    simpa only [show 2*(2*k*(s+1)) = (s+1)*(4*k) by ring] using Nat.mul_lt_mul_of_pos_left small (Nat.succ_pos s)
  have many : 2 ≤ (s+1)*m := sm.trans (Nat.le_mul_of_pos_left m (Nat.succ_pos s))
  have bound := WellNestedWordProblem.Exchange.Bound.event_bound_at e grid (n:=n) (@order s m) order_perm (by simp [s]) inner outer many U mark pos neg wt δ A
    (fun x y => (hp x).trans (hp y).symm) (fun x y => (hn x).trans (hn y).symm) inject rev
    (fun i x => by dsimp [wt]; split <;> first | exact a.nonneg _ | exact b.nonneg _)
    (fun i => by dsimp [wt]; split <;> first | exact a.total | exact b.total)
    hδ (fun i x => by dsimp [wt]; split <;> first | exact aw _ | exact bw _)
    (fun z _ => exactSize z) (fun z hz => accepted e mark hm pos neg rev z (Finset.mem_filter.mp hz).2)
  have lower := WellNestedWordProblem.Exchange.Bipartition.complete L rel a b
  change prob^power ≤ ∑ z, if Good L rel z then ∏ i, wt i (z i) else 0 at lower
  have event : (∑ z, if Good L rel z then ∏ i, wt i (z i) else 0) = ∑ z ∈ A, ∏ i, wt i (z i) := by
    simp [A,Finset.sum_filter]
  rw [event] at lower
  refine (lower.trans bound).trans (mul_le_mul_of_nonneg_right ?_ hδ)
  exact_mod_cast (show factor k₁ D n ≤ factor k₁ D ((s+1)*m*(1+2*d)) by unfold factor; gcongr)

theorem commuting_probability [Finite T] [Nonempty T] (e : T → G)
    (wn : WellNestedMCFG.IsWellNestedMCFL {w | value e w = 1}) :
    ∃ (power cells k D : Nat), 0 < power ∧
    ∀ (U : Type) [Fintype U] [Nonempty U] (a b : Law U) (mark : T) (pos neg : U → List T)
      (d : Nat) (δ : ℝ),
      e mark = 1 → (∀ z, (pos z).length = d) → (∀ z, (neg z).length = d) →
      Function.Injective (fun z => value e (pos z)) →
      (∀ z, value e (neg z) = (value e (pos z))⁻¹) →
      0 ≤ δ → (∀ x, a.atom x ≤ δ) → (∀ y, b.atom y ≤ δ) →
      let prob := a.avg (fun x => b.avg (commTest (fun z => value e (pos z)) x))
      prob^power ≤ (factor k D (cells*(1+2*d)) : ℝ)*δ :=
  commuting_probability_of_grid e (WellNestedWordProblem.Exchange.Cells.grid_law wn)

#print axioms commuting_probability
#print axioms accepted
end WellNestedWordProblem.Exchange.Commuting
