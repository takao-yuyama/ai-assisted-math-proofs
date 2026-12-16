import WNExchangePositive

/-! A cyclic row of aligned independent cells and the positive equation
selected by a periodic record of a torsion word. -/
namespace WellNestedWordProblem.Exchange.TorsionEquation
open WellNestedWordProblem.Exchange.Period WellNestedWordProblem.Exchange.PeriodicCells WellNestedWordProblem.Exchange.TorsionRecord WellNestedWordProblem.Exchange.Mixed
open WellNestedWordProblem.ThreeTree.Grammar WellNestedWordProblem.Exchange.Word
variable {X T G : Type} [Group G] {R w k : Nat}

def block (hw : 0<w) (spell : X → Fin w → T) (x : X) : List T :=
  segment (fun j => spell x ⟨j%w,Nat.mod_lt _ hw⟩) 0 w

def letters (hr : 0<R) (hw : 0<w) (spell : X → Fin w → T) (z : Fin R → X) (i : Fin R) : T :=
  spell (z ⟨column R w i,Nat.mod_lt _ hr⟩) ⟨i.val%w,Nat.mod_lt _ hw⟩

def tagged (hw : 0<w) (hr : 0<R) (spell : X → Fin w → T) (z : Fin R → X) (i : Fin R) :=
  (letters hr hw spell z i,i.val%w==0)

theorem column_mod (R w n : Nat) (align : w∣R) : column R w (n%R) = column R w n := by
  apply Nat.ModEq.add_left_cancel' (n%w)
  change (n%w + (n%R)/w*w) %R = (n%w+n/w*w) %R
  rw [Nat.mul_comm ((n%R)/w),Nat.mul_comm (n/w),←Nat.mod_mod_of_dvd n align,Nat.mod_add_div,
    Nat.mod_mod_of_dvd n align,Nat.mod_add_div,Nat.mod_mod]

theorem stream (hw : 0<w) (hr : 0<R) (align : w∣R) (spell : X → Fin w → T)
    (z : Fin R → X) (i : Nat) : periodic hr (tagged hw hr spell z) i =
    (spell (z ⟨column R w i,Nat.mod_lt _ hr⟩) ⟨i%w,Nat.mod_lt _ hw⟩,i%w==0) := by
  simp [periodic,tagged,letters,column_mod _ _ _ align,Nat.mod_mod_of_dvd i align]

private theorem segment_ext (f g : Nat → T) (a b n : Nat)
    (h : ∀ j<n, f (a+j) = g (b+j)) : segment f a n = segment g b n := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih =>
    simp only [WellNestedWordProblem.Exchange.Period.segment,List.cons.injEq]
    exact ⟨by simpa using h 0 (by omega),ih _ _ (fun j hj => by simpa [Nat.add_assoc] using h (1+j) (by omega))⟩

theorem cell (hr : 0<R) (hw : 0<w) (align : w∣R) (spell : X → Fin w → T) (z : Fin R → X)
    (i : Nat) (hi : i%w=0) : (segment (periodic hr (tagged hw hr spell z)) i w).map Prod.fst =
      block hw spell (z ⟨i%R,Nat.mod_lt _ hr⟩) := by
  have project (n a : Nat) : (segment (periodic hr (tagged hw hr spell z)) a n).map Prod.fst =
      segment (fun p => (periodic hr (tagged hw hr spell z) p).1) a n := by
    induction n generalizing a with
    | zero => rfl
    | succ n ih => simp [WellNestedWordProblem.Exchange.Period.segment,ih]
  rw [project]
  apply segment_ext
  intro j hj
  obtain ⟨q,rfl⟩ := Nat.dvd_of_mod_eq_zero hi
  rw [stream hw hr align]
  simp only [column,base,Nat.mul_add_div hw,Nat.div_eq_of_lt hj,Nat.add_zero,Nat.mul_add_mod,
    Nat.zero_add]
  apply congrArg (fun h : Fin R => spell (z h) ⟨j%w,Nat.mod_lt _ hw⟩)
  apply Fin.ext
  exact congrArg (·%R) (Nat.mul_comm q w)

/-- For every fixed assignment outside the isolated cell and each value of
that cell, the same ordered polynomial evaluates to the same group element
as the entire reconstructed word. -/
theorem equation (e : T → G) (len : G → Nat) (norm : ∀ u, len (value e u) ≤ u.length) (hr : 0<R) (hw : 0<w) (align : w∣R)
    (spell : X → Fin w → T) (z : Fin R → X) (c : Fin R) (ctx : Context (T×Bool))
    (data : Fin k → Fin R × Fin R)
    (avoid : ∀ j∈holes ctx, column R w (spanOf data j).1 ≠ c.val ∧
      column R w ((spanOf data j).1+(spanOf data j).2) ≠ c.val) :
    ∃ P : List (Symbol G), Symbol.var false ∉ P ∧
      degree P = (((holes ctx).map (spanOf data)).flatMap (heads R w)).count c.val ∧
      WellNestedWordProblem.Exchange.Positive.cost len P ≤ ctx.length*(R+1) ∧
      ∀ x, WellNestedWordProblem.Exchange.Mixed.read (value e (block hw spell x)) P =
        value e ((plug ctx (pieces hr (tagged hw hr spell (Function.update z c x)) data)).map Prod.fst) := by
  classical
  let letter (x : X) := periodic hr (tagged hw hr spell (Function.update z c x))
  have frozen (x : X) (i : Nat) (off : column R w i ≠ c.val) : letter x i = letter (z c) i := by
    have different : (⟨column R w i,Nat.mod_lt _ hr⟩ : Fin R) ≠ c := fun h => off (congrArg Fin.val h)
    simp [letter,stream hw hr align,Function.update_of_ne different]
  have whole (x : X) (i : Nat) (hi : i%w=0) (hc : i%R=c.val) :
      value (fun p : T×Bool => e p.1) (segment (letter x) i w) = value e (block hw spell x) := by
    have eq : (⟨i%R,Nat.mod_lt _ hr⟩ : Fin R) = c := Fin.ext hc
    rw [show value (fun p : T×Bool => e p.1) (segment (letter x) i w) = value e ((segment (letter x) i w).map Prod.fst) by simp [value,Function.comp_def]]
    simp only [letter,cell hr hw align spell _ i hi,eq,Function.update_self]
  have short (j : Nat) : (spanOf data j).2 ≤ R := by
    by_cases h : j<k
    · simp [spanOf,h,Nat.le_of_lt (data ⟨j,h⟩).2.isLt]
    · simp [spanOf,h]
  have projection (u : List (T×Bool)) : len (value (fun p : T×Bool => e p.1) u) ≤ u.length := by
    simpa [value,Function.comp_def] using norm (u.map Prod.fst)
  obtain ⟨P,hP,deg,budget,shape⟩ := WellNestedWordProblem.Exchange.Positive.template (fun p : T×Bool => e p.1) len projection R w c.val hw ctx (spanOf data)
    (fun j hj => ⟨short j,avoid j hj⟩) letter (z c) (fun x => value e (block hw spell x)) frozen whole
  refine ⟨P,hP,by simpa [List.flatMap_map,Function.comp_def] using deg,?_,fun x => ?_⟩
  · have total := WellNestedWordProblem.ThreeTree.nsum_le (holes ctx) (g:=fun _ => R) (fun j _ => short j)
    rw [WellNestedWordProblem.ThreeTree.nsum_const] at total
    have few : (holes ctx).length ≤ ctx.length := List.length_filterMap_le _ _
    rw [Nat.mul_succ]
    exact budget.trans (by unfold WellNestedWordProblem.ThreeTree.nsum at total; have := total.trans (Nat.mul_le_mul_right R few); omega)
  rw [shape]
  rw [show pieces hr (tagged hw hr spell (Function.update z c x)) data = _ from funext (pieces_eq hr _ data)]
  simp [letter,value,Function.comp_def]

#print axioms equation
end WellNestedWordProblem.Exchange.TorsionEquation
