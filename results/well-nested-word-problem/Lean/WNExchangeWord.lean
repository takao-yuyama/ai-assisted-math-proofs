import WNExchangePositions
import WNExchangeProbability
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! Cancellation in the serpentine array and in a fixed exchange record. -/

namespace WellNestedWordProblem.Exchange.Word
open WellNestedWordProblem.Exchange.Positions
variable {G T K : Type} [Group G]

def value (e : T → G) (w : List T) := (w.map e).prod

@[simp] theorem value_append (e : T → G) (u v : List T) :
    value e (u ++ v) = value e u * value e v := by simp [value]

/-- In one row, the inverse incoming edge labels can be moved before the
outgoing ones by commuting only labels from opposite parity classes. -/
theorem row (cs : List K) (inc out : K → G)
    (cross : ∀ i ∈ cs, ∀ j ∈ cs, Commute (out i) (inc j)) :
    (cs.map (fun j => inc j * out j)).prod = (cs.map inc).prod * (cs.map out).prod := by
  induction cs with
  | nil => simp
  | cons i cs ih =>
    have h : Commute (out i) (cs.map inc).prod := by
      apply Commute.list_prod_right
      intro x hx
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
      exact cross i (by simp) j (by simp [hj])
    rw [List.map_cons, List.prod_cons, ih (fun i hi j hj => cross i (by simp [hi]) j (by simp [hj]))]
    simp only [List.map_cons,List.prod_cons]
    simpa only [mul_assoc] using congrArg (fun t : G => inc i * (t * (cs.map out).prod)) h.eq

theorem reversed_incoming (order : List K) (f : K → G) :
    (order.reverse.map (fun i => (f i)⁻¹)).prod = ((order.map f).prod)⁻¹ := by
  rw [List.prod_inv_reverse]
  simp [List.map_map,Function.comp_def]

def snakeOrder (cs : List K) : Nat → List K
  | 0 => cs
  | i+1 => (snakeOrder cs i).reverse

theorem telescope (f : Nat → G) (n : Nat) :
    ((List.range n).map (fun i => (f i)⁻¹*f (i+1))).prod = (f 0)⁻¹*f n := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ,ih,mul_assoc]

private theorem value_flatMap (e : T → G) (xs : List K) (f : K → List T) :
    value e (xs.flatMap f) = (xs.map (fun i => value e (f i))).prod := by
  induction xs with
  | nil => simp [value]
  | cons i is ih => simp [ih]

/-- For every assignment in the complete bipartite commuting event, the
serpentine traversal of the expanded cell spellings is a word for the identity.
Cells can include identity-valued marked padding. -/
theorem snake_accepted (e : T → G) (cs : List K) (n : Nat) (edge : Nat → K → G)
    (cell : Nat → K → List T)
    (reads : ∀ i < n, ∀ j ∈ snakeOrder cs i,
        value e (cell i j) = (edge i j)⁻¹ * edge (i+1) j)
    (comm : ∀ i < n, ∀ j ∈ snakeOrder cs i, ∀ k ∈ snakeOrder cs i,
        Commute (edge (i+1) j) (edge i k))
    (bottom : ∀ j, edge 0 j = 1) (top : ∀ j, edge n j = 1) :
    value e ((List.range n).flatMap (fun i => (snakeOrder cs i).flatMap (cell i))) = 1 := by
  let level (i : Nat) := ((snakeOrder cs i).reverse.map (edge i)).prod
  have atrow (i : Nat) (hi : i < n) :
      value e ((snakeOrder cs i).flatMap (cell i)) = (level i)⁻¹*level (i+1) := by
    rw [value_flatMap,List.map_congr_left (reads i hi), row]
    · have h := reversed_incoming (snakeOrder cs i).reverse (edge i)
      simpa [level,snakeOrder] using congrArg (fun t : G => t*((snakeOrder cs i).map (edge (i+1))).prod) h
    · intro j hj k hk
      exact (comm i hi j hj k hk).inv_right
  rw [value_flatMap, List.map_congr_left (fun i hi => atrow i (List.mem_range.mp hi)),telescope]
  have h0 : edge 0 = fun _ => 1 := funext bottom
  have hn : edge n = fun _ => 1 := funext top
  simp [level,h0,hn]


/-- Concatenation in literal positions, for the actual mask operation. -/
theorem overlay_append (a b : List Bool) (u v u' v' : List T)
    (l : a.length = u.length) (r : a.length = v.length) :
    overlay (a++b) (u++u') (v++v') = overlay a u v ++ overlay b u' v' := by
  induction a generalizing u v with
  | nil => cases u <;> cases v <;> simp_all [overlay]
  | cons x a ih =>
    cases u with
    | nil => simp at l
    | cons y u =>
      cases v with
      | nil => simp at r
      | cons z v =>
        have he := ih u v (by simpa using l) (by simpa using r)
        simpa [overlay, List.zip, List.zipWith] using congrArg (List.cons (if x then z else y)) he

theorem overlay_fixed (m : List Bool) (u : List T) (h : m.length = u.length) :
    overlay m u u = u := by
  induction m generalizing u with
  | nil => cases u <;> simp_all [overlay]
  | cons x m ih =>
    cases u with
    | nil => simp at h
    | cons y u =>
      simpa [overlay, List.zip, List.zipWith] using congrArg (List.cons y) (ih u (by simpa using h))

theorem overlay_constant (b : Bool) (u v : List T) (l : u.length = v.length) :
    overlay (List.replicate u.length b) u v = (if b then v else u) := by
  induction u generalizing v with
  | nil => cases v <;> simp_all [overlay]
  | cons x u ih =>
    cases v with
    | nil => simp at l
    | cons y v =>
      have he := ih v (by simpa using l)
      cases b with
      | false => simpa [overlay,List.zip,List.zipWith,List.replicate_succ] using congrArg (List.cons x) he
      | true => simpa [overlay,List.zip,List.zipWith,List.replicate_succ] using congrArg (List.cons y) he

/-- For frozen other coordinates, these three substrings remain unchanged
when the one varied coordinate occurs twice. -/
structure Frame (T : Type) where
  pre : List T
  gap : List T
  post : List T

def Frame.fill (F : Frame T) (x y : List T) : List T := F.pre ++ x ++ F.gap ++ y ++ F.post

theorem overlay_frame (F : Frame T) (mf : Frame Bool) (b : Bool) (x y x' y' : List T)
    (hp : mf.pre.length = F.pre.length) (hg : mf.gap.length = F.gap.length)
    (hs : mf.post.length = F.post.length) (hx : x.length = x'.length) (hy : y.length = y'.length) :
    overlay (mf.fill (List.replicate x.length b) (List.replicate y.length (!b)))
      (F.fill x y) (F.fill x' y') = F.fill (if b then x' else x) (if b then y else y') := by
  simp only [Frame.fill,List.append_assoc]
  rw [overlay_append _ _ _ _ _ _ hp hp,
      overlay_append _ _ _ _ _ _ (List.length_replicate ..) ((List.length_replicate ..).trans hx),
      overlay_append _ _ _ _ _ _ hg hg,
      overlay_append _ _ _ _ _ _ (List.length_replicate ..) ((List.length_replicate ..).trans hy),
      overlay_fixed _ _ hp,overlay_fixed _ _ hg,overlay_fixed _ _ hs,
      overlay_constant _ _ _ hx,overlay_constant _ _ _ hy]
  cases b <;> simp

/-- Freezing every coordinate except z, two successful assignments from the
same record give the same group element z. Either side of the mask may contain
the forward occurrence. -/
theorem unique_value (e : T → G) (F : Frame T) (mf : Frame Bool) (b : Bool)
    (x y x' y' : List T)
    (hp : mf.pre.length = F.pre.length) (hg : mf.gap.length = F.gap.length)
    (hs : mf.post.length = F.post.length) (hx : x.length = x'.length) (hy : y.length = y'.length)
    (rev : value e y = (value e x)⁻¹) (rev' : value e y' = (value e x')⁻¹)
    (orig : value e (F.fill x y) = 1)
    (swapped : value e (overlay (mf.fill (List.replicate x.length b) (List.replicate y.length (!b)))
      (F.fill x y) (F.fill x' y')) = 1) : value e x = value e x' := by
  rw [overlay_frame _ _ _ _ _ _ _ hp hg hs hx hy] at swapped
  have eq := orig.trans swapped.symm
  cases b with
  | false =>
    simp only [Bool.false_eq_true,ite_false,Frame.fill,value_append] at eq
    have h := mul_left_cancel (mul_right_cancel eq)
    exact inv_injective (rev.symm.trans (h.trans rev'))
  | true =>
    simp only [ite_true,Frame.fill,value_append] at eq
    exact mul_left_cancel (mul_right_cancel (mul_right_cancel (mul_right_cancel eq)))

#print axioms row
#print axioms reversed_incoming
#print axioms snake_accepted
#print axioms unique_value

end WellNestedWordProblem.Exchange.Word
