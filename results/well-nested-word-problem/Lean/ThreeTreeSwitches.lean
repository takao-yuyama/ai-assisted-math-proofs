import ThreeTreeParse

/-! A union of k node components has at most 2k changes; erasing letters cannot
increase that count. -/

namespace WellNestedWordProblem.ThreeTree

theorem jump_triangle (x y z : Bool) : jump x z≤jump x y+jump y z := by
  cases x <;> cases y <;> cases z <;> decide

theorem walk_cons (x a y : Bool) (l : List Bool) :
    walkCost x (a::l) y = jump x a + walkCost a l y := by simp [walkCost, flips, finish, Nat.add_assoc]

theorem initial_change (x z y : Bool) (l : List Bool) : walkCost x l y≤jump x z+walkCost z l y := by
  cases l with
  | nil => simpa [walkCost,flips,finish] using jump_triangle x z y
  | cons a l =>
    rw [walk_cons, walk_cons]
    have t := jump_triangle x z a
    omega

theorem append_switches (x z y : Bool) (l r : List Bool) :
    walkCost x (l++r) y ≤ walkCost x l z + walkCost z r y := by
  induction l generalizing x with
  | nil => simpa [walkCost,flips,finish] using initial_change x z y r
  | cons a l ih =>
    simp only [List.cons_append, walk_cons]
    have h := ih a
    omega

theorem sublist_switches {l r : List Bool} (sub : l.Sublist r) (x y : Bool) :
    walkCost x l y≤walkCost x r y := by
  induction sub generalizing x with
  | slnil => exact Nat.le_refl _
  | cons a sub ih =>
    rw [walk_cons]
    exact Nat.le_trans (initial_change _ _ _ _) (Nat.add_le_add_left (ih a) _)
  | cons_cons a sub ih =>
    rw [walk_cons, walk_cons]
    exact Nat.add_le_add_left (ih a) _

private theorem rep_uniform (n : Nat) (a y : Bool) :
    walkCost a (List.replicate n a) y = jump a y := by
  induction n with
  | zero => simp [walkCost,flips,finish]
  | succ n ih => simp [List.replicate_succ, walk_cons, ih, jump]

private theorem rep_one (n : Nat) : walkCost false (List.replicate n true) false ≤ 2 := by
  cases n with
  | zero => decide
  | succ n => rw [List.replicate_succ, walk_cons, rep_uniform]; decide

theorem Grammar.painted_switches (c : Grammar.Context T) (xs : WellNestedWordProblem.WellNestedInsertion.Tuple T) :
    walkCost false ((Grammar.painted c xs).map Prod.snd) false ≤ 2*(Grammar.holes c).length := by
  induction c with
  | nil => change walkCost false [] false ≤ 0; decide
  | cons a c ih =>
    cases a with
    | inl t =>
      change walkCost false (false :: (Grammar.painted c xs).map Prod.snd) false ≤ 2*(Grammar.holes c).length
      rw [walk_cons]
      simpa only [jump, ite_true, Nat.zero_add] using ih
    | inr j =>
      let left := ((xs j).map (fun t => (t,true))).map Prod.snd
      have uniform : left=List.replicate (xs j).length true := by simp [left,List.map_map,Function.comp_def,List.map_const']
      have cuts := append_switches false false false left ((Grammar.painted c xs).map Prod.snd)
      have le : walkCost false left false ≤ 2 := uniform ▸ rep_one _
      change walkCost false ((((xs j).map (fun t => (t,true))) ++ Grammar.painted c xs).map Prod.snd) false ≤ 2*((Grammar.holes c).length+1)
      rw [List.map_append]
      change walkCost false (left++_) false ≤ _
      omega

end WellNestedWordProblem.ThreeTree
