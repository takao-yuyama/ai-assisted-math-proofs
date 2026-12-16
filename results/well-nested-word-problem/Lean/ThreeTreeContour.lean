import ThreeTreeTape

/-! Discrete depth-first contours. The two artificial root ports supply the initial
and final comparison bits. Internal junctions use the actual adjacent blocks. -/

namespace WellNestedWordProblem.ThreeTree

structure Gates where
  down : Vertex → Block
  up : Vertex → Block
  leaf : Vertex → Block

def Gates.inside (g : Gates) (b : Nat) : Nat → Vertex → List Bool
  | 0, v => (g.leaf v).bits
  | h+1, v => (List.range b).flatMap (fun i =>
      (g.down (i::v)).bits ++ g.inside b h (i::v) ++ (g.up (i::v)).bits)

def Gates.ports (g : Gates) (v : Vertex) (i : Nat) : Bool × Bool := ((g.down (i::v)).first,(g.up (i::v)).last)
def Gates.charge (g : Gates) (v : Vertex) (i : Nat) : Nat := (g.down (i::v)).internal+(g.up (i::v)).internal

def Gates.localCost (g : Gates) (b : Nat) : Nat → Vertex → Nat
  | 0, v => walkCost (g.down v).last (g.leaf v).bits (g.up v).first
  | _+1, v => junction (g.down v).last (g.up v).first ((List.range b).map (g.ports v)) +
      nsum (List.range b) (g.charge v)

def Gates.cost (g : Gates) (b h : Nat) (v : Vertex) : Nat :=
  walkCost (g.down v).last (g.inside b h v) (g.up v).first

theorem bracket (x y : Bool) (u v : Block) (a r : List Bool) :
    walkCost x ((u.bits++a++v.bits)++r) y =
      jump x u.first + u.internal + walkCost u.last a v.first + v.internal + walkCost v.last r y := by
  simp only [walkCost, flips_append, finish_append, (u.summary _).1, (u.summary _).2,
    (v.summary _).1, (v.summary _).2]
  omega

private theorem flatten_cost (g : Gates) (b h : Nat) (v : Vertex) (l : List Nat) (x y : Bool) :
    walkCost x (l.flatMap (fun i => (g.down (i::v)).bits ++ g.inside b h (i::v) ++ (g.up (i::v)).bits)) y =
      junction x y (l.map (g.ports v)) + nsum l (g.charge v) + nsum l (fun i => g.cost b h (i::v)) := by
  induction l generalizing x with
  | nil => simp [walkCost, flips, finish, junction]
  | cons i l ih =>
    simp only [List.flatMap_cons, bracket, List.map_cons, nsum_cons]
    rw [ih]
    simp only [Gates.ports, junction, Gates.charge, Gates.cost]
    omega

/-- Internal block changes and changes across adjacent blocks account for every
letter-level switch exactly once. -/
theorem Gates.cost_step (g : Gates) (b h : Nat) (v : Vertex) :
    g.cost b (h+1) v = g.localCost b (h+1) v + nsum (List.range b) (fun i => g.cost b h (i::v)) :=
  flatten_cost g b h v _ _ _

def valid (b : Nat) (v : Vertex) : Bool := v.all (fun i => decide (i < b))

theorem valid_cons {b i : Nat} {v : Vertex} (vi : valid b v=true) (ib : i<b) : valid b (i::v)=true := by
  simp [valid] at vi ⊢
  exact ⟨ib,vi⟩

def Gates.bad (g : Gates) (b h : Nat) (v : Vertex) : Bool :=
  !(valid b v && decide (v.length ≤ h) && decide (g.localCost b (h-v.length) v = 0))

theorem Gates.good_iff (g : Gates) (b h : Nat) (v : Vertex) :
    g.bad b h v=false ↔ valid b v=true ∧ v.length≤h ∧ g.localCost b (h-v.length) v=0 := by
  simp only [bad, Bool.not_eq_false', Bool.and_eq_true, decide_eq_true_eq]
  grind

/-- Bound only on real edges at the tree height in question. -/
def Gates.Paired (g : Gates) (b h : Nat) : Prop := ∀ v i, valid b v=true → v.length<h → i<b →
  (g.down (i::v)).internal=0 → (g.up (i::v)).internal=0 → (g.down (i::v)).first=(g.up (i::v)).first

theorem Gates.adjacent (g : Gates) (b h : Nat) (paired : g.Paired b h) (v : Vertex) (i : Nat)
    (ib : i<b) (good : g.bad b h v=false) (child : g.bad b h (i::v)=false) :
    (g.down v).last=(g.down (i::v)).last := by
  obtain ⟨validV,_,zero⟩ := (g.good_iff b h v).mp good
  have clen := ((g.good_iff b h (i::v)).mp child).2.1
  simp only [List.length_cons] at clen
  have depth : v.length < h := by omega
  obtain ⟨n,N⟩ : ∃ n, h-v.length = n+1 := ⟨h-v.length-1, by omega⟩
  rw [N] at zero
  change junction _ _ _ + nsum (List.range b) (g.charge v) = 0 at zero
  have value {j : Nat} (hj : j∈List.range b) : g.charge v j=0 := by
    have sum : nsum (List.range b) (g.charge v) = 0 := by omega
    have zero_at {l : List Nat} (eqn : nsum l (g.charge v)=0) : ∀ k∈l, g.charge v k=0 := by
      induction l with
      | nil => simp
      | cons k l ih =>
        simp only [nsum_cons] at eqn
        have mk : g.charge v k = 0 := by omega
        have ml := ih (show nsum l (g.charge v)=0 by omega)
        simpa using ⟨mk, ml⟩
    exact zero_at sum j hj
  have pure {j : Nat} (hj : j∈List.range b) :
      (g.down (j::v)).internal=0 ∧ (g.up (j::v)).internal=0 := by
    have V := value hj; unfold charge at V; omega
  have matching : ∀ p∈(List.range b).map (g.ports v), p.1=p.2 := by
    intro p hp
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    obtain ⟨d,u⟩ := pure hj
    exact (paired v j validV depth (List.mem_range.mp hj) d u).trans ((g.up (j::v)).pure u).1.symm
  have points := (junction_uniform _ (g.down v).last (g.up v).first matching (show junction (g.down v).last (g.up v).first _=0 by omega)).1
  have hi : i∈List.range b := List.mem_range.mpr ib
  have atI := points (g.ports v i) (List.mem_map.mpr ⟨i,hi,rfl⟩)
  exact atI.symm.trans ((g.down (i::v)).pure (pure hi).1).1.symm

theorem Gates.leaf_color (g : Gates) (b h : Nat) (v : Vertex) (len : v.length=h)
    (good : g.bad b h v=false) : (g.leaf v).fraction = (bit (g.down v).last : Rat) := by
  have zero := ((g.good_iff b h v).mp good).2.2
  rw [len, Nat.sub_self] at zero
  change flips (g.down v).last (g.leaf v).bits + _ = 0 at zero
  rw [((g.leaf v).summary _).1] at zero
  have h0 : (g.leaf v).internal=0 := by omega
  have same := jump_zero (show jump (g.down v).last (g.leaf v).first=0 by omega)
  rw [(g.leaf v).pure_fraction h0, same]

def Gates.vertexFraction (g : Gates) (h : Nat) (v : Vertex) : Rat :=
  if v.length=h then (g.leaf v).fraction else (bit (g.down v).last : Rat)

def Gates.colored (g : Gates) (b h : Nat) (paired : g.Paired b h) : Colored b h where
  color := fun v => (g.down v).last
  bad := g.bad b h
  fraction := g.vertexFraction h
  neighbors := g.adjacent b h paired
  leafLow v := by
    cases e : g.bad b h v
    · by_cases atLeaf : v.length=h
      · simp [vertexFraction, atLeaf, g.leaf_color b h v atLeaf e, bit]; grind
      · simp [vertexFraction, atLeaf, bit]; grind
    · have range := (g.leaf v).fraction_range
      cases c : (g.down v).last <;> simp [bit, vertexFraction, c] <;> split <;> grind
  leafHigh v := by
    cases e : g.bad b h v
    · by_cases atLeaf : v.length=h
      · simp [vertexFraction, atLeaf, g.leaf_color b h v atLeaf e, bit]; grind
      · simp [vertexFraction, atLeaf, bit]; grind
    · have range := (g.leaf v).fraction_range
      cases c : (g.down v).last <;> simp [bit, vertexFraction, c] <;> split <;> grind

private theorem Gates.local_bound (g : Gates) (b H h : Nat) (v : Vertex) (validV : valid b v=true)
    (height : v.length+h=H) : bit (g.bad b H v) ≤ g.localCost b h v := by
  have rem : H-v.length=h := by omega
  cases mark : g.bad b H v
  · simp [bit]
  · have pos : 0 < g.localCost b h v := by
      by_cases z : g.localCost b h v=0
      · have cleared := (g.good_iff b H v).mpr ⟨validV, by omega, by rw [rem]; omega⟩
        simp [mark] at cleared
      · omega
    simp [bit]; omega

theorem Gates.special_count (g : Gates) (b H h : Nat) (v : Vertex) (validV : valid b v=true)
    (height : v.length+h=H) : specials b (g.bad b H) h v ≤ g.cost b h v := by
  induction h generalizing v with
  | zero => exact g.local_bound b H 0 v validV height
  | succ h ih =>
    have subs := nsum_le (List.range b) (fun i hi => ih (i::v) (valid_cons validV (List.mem_range.mp hi))
      (by simp; omega))
    rw [cost_step]
    exact Nat.add_le_add (g.local_bound b H (h+1) v validV height) subs

theorem Gates.marked_le (g : Gates) (b h : Nat) (paired : g.Paired b h) :
    (g.colored b h paired).marked ≤ g.cost b h [] := g.special_count b h h [] rfl (by simp)

end WellNestedWordProblem.ThreeTree
