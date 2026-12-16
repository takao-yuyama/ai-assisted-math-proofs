import InterchangeTable
import InterchangeOccurrences
import IntervalCuts

namespace TreeAdjoiningLanguages.InterchangeBound
open TreeAdjoiningLanguages.InterchangeTable TreeAdjoiningLanguages.InterchangeOccurrences MullerSchupp.HeadSimulation MullerSchupp.GrammarDifferences
abbrev Cell (m : Nat) := Row × Fin m
abbrev Pos (m k : Nat) := Cell m × Fin (k+1)

def expand {A B : Type} (l : List A) (f : A → List B) :=
  l.flatMap fun a => (f a).map (a, ·)

theorem expand_nodup {A B : Type} {l : List A} {f : A → List B}
    (hl : l.Nodup) (hf : ∀ a ∈ l, (f a).Nodup) : (expand l f).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro a ha
    apply List.pairwise_map.mpr
    exact (hf a ha).imp (by intro x y ne eq; exact ne (congrArg Prod.snd eq))
  · apply hl.imp
    intro a b ne x hx y hy eq
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
    exact ne (congrArg Prod.fst eq)

theorem expand_length {A B : Type} {l : List A} {f : A → List B} {n : Nat}
    (hf : ∀ a ∈ l, (f a).length = n) : (expand l f).length = l.length*n := by
  induction l with
  | nil => simp [expand]
  | cons a l ih =>
    have e := hf a (by simp)
    have t := ih (fun a ha => hf a (by simp [ha]))
    simp [expand] at t ⊢
    rw [e,t,Nat.add_mul]; omega

def cells {m : Nat} (order : Row → List (Fin m)) := expand (List.finRange 5) order
def positions {m : Nat} (k : Nat) (order : Row → List (Fin m)) :=
  expand (cells order) (fun _ => List.finRange (k+1))
def marked {m k} (p : Pos m k) := p.2 == 0

theorem cells_nodup {m} {order : Row → List (Fin m)}
    (visits : ∀ r, (order r).Perm (List.finRange m)) : (cells order).Nodup :=
  expand_nodup (List.nodup_finRange _) (fun r _ => (visits r).nodup_iff.mpr (List.nodup_finRange _))

theorem all_cells {m} {order : Row → List (Fin m)}
    (visits : ∀ r, (order r).Perm (List.finRange m)) (c : Cell m) : c ∈ cells order := by
  exact List.mem_flatMap.mpr ⟨c.1,List.mem_finRange _,List.mem_map.mpr
    ⟨c.2,(visits _).mem_iff.mpr (List.mem_finRange _),rfl⟩⟩

theorem cells_length {m} {order : Row → List (Fin m)}
    (visits : ∀ r, (order r).Perm (List.finRange m)) : (cells order).length = 5*m := by
  simpa [cells] using expand_length (l := List.finRange 5) (fun r _ => (visits r).length_eq.trans List.length_finRange)

theorem marked_expand {m k} (l : List (Cell m)) :
    (expand l (fun _ => List.finRange (k+1))).filter marked = l.map (·,0) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change (((List.finRange (k+1)).map (a,·)) ++ expand l (fun _ => List.finRange (k+1))).filter marked = _
    rw [List.filter_append,ih,List.finRange_succ]
    simp [marked,List.map_map,List.filter_map,Function.comp_def]
    intro i h; have := congrArg Fin.val h; simp at this

def letters {m k} {T : Type} (code : Row → Fin m → Bool → List T)
    (width : ∀ r c b, (code r c b).length = k+1) (bits : Bits m) (p : Pos m k) : T :=
  (code p.1.1 p.1.2 (bits p.1.1 p.1.2))[p.2.val]'(by rw [width]; exact p.2.isLt)

theorem positions_word {m k} {T : Type} (order : Row → List (Fin m))
    (code : Row → Fin m → Bool → List T) (width : ∀ r c b, (code r c b).length = k+1)
    (bits : Bits m) :
    (positions k order).map (letters code width bits) = tableWord order code bits := by
  have cell (a : Cell m) : ((List.finRange (k+1)).map (a,·)).map (letters code width bits)
       = code a.1 a.2 (bits a.1 a.2) := by
    apply List.ext_getElem
    · simp [width]
    · intro i hi hj
      simp [letters]
  simp only [positions,cells,expand,List.map_flatMap, List.flatMap_assoc, List.flatMap_map,tableWord]
  simp [cell]

structure Shape (P : Type) where
  pre : List P
  u : List P
  gap : List P
  v : List P
  post : List P

def Shape.full {P} (s : Shape P) := s.pre ++ s.u ++ s.gap ++ s.v ++ s.post
def Shape.sizes {P} (s : Shape P) := (s.pre.length,s.u.length,s.gap.length,s.v.length)
def shapeOf {N P h start w} (o : @Occurrence N P h start w) : Shape P :=
  ⟨o.pre,o.u,o.gap,o.v,o.post⟩

theorem shape_eq {P} {s t : Shape P} (hf : s.full = t.full) (hs : s.sizes = t.sizes) : s = t := by
  rcases s with ⟨a,b,c,d,e⟩; rcases t with ⟨a',b',c',d',e'⟩
  simp [Shape.sizes] at hs
  simp only [Shape.full,List.append_assoc] at hf
  obtain ⟨h₁,t₁⟩ := List.append_inj hf hs.1
  obtain ⟨h₂,t₂⟩ := List.append_inj t₁ hs.2.1
  obtain ⟨h₃,t₃⟩ := List.append_inj t₂ hs.2.2.1
  obtain ⟨h₄,h₅⟩ := List.append_inj t₃ hs.2.2.2
  subst a'; subst b'; subst c'; subst d'; subst e'
  rfl

def Shape.inside {P} [DecidableEq P] (s : Shape P) (p : P) : Bool := decide (p ∈ s.u ∨ p ∈ s.v)

theorem Shape.parts {P} [DecidableEq P] (s : Shape P) (nd : s.full.Nodup) :
    (∀ p ∈ s.pre, s.inside p = false) ∧ (∀ p ∈ s.u, s.inside p = true) ∧
    (∀ p ∈ s.gap, s.inside p = false) ∧ (∀ p ∈ s.v, s.inside p = true) ∧
    (∀ p ∈ s.post, s.inside p = false) := by
  simp only [Shape.full,List.Nodup,List.pairwise_append,List.mem_append] at nd
  simp only [Shape.inside,decide_eq_false_iff_not,decide_eq_true_eq]
  grind

theorem Shape.pattern {P} [DecidableEq P] (s : Shape P) (nd : s.full.Nodup) :
    s.full.map s.inside = List.replicate s.pre.length false ++
      TreeAdjoiningLanguages.IntervalCuts.intervalBlocks [(s.u.length,s.gap.length),(s.v.length,s.post.length)] := by
  obtain ⟨p,u,g,v,e⟩ := s.parts nd
  simp only [Shape.full,List.map_append,List.map_eq_replicate_iff.mpr p,
    List.map_eq_replicate_iff.mpr u,List.map_eq_replicate_iff.mpr g,
    List.map_eq_replicate_iff.mpr v,List.map_eq_replicate_iff.mpr e,
    TreeAdjoiningLanguages.IntervalCuts.intervalBlocks,List.append_nil,List.append_assoc]

theorem Shape.mixed_word {P T} [DecidableEq P] (s : Shape P) (nd : s.full.Nodup) (x y : P → T) :
    s.full.map (fun p => if s.inside p then x p else y p) =
    s.pre.map y ++ s.u.map x ++ s.gap.map y ++ s.v.map x ++ s.post.map y := by
  obtain ⟨p,u,g,v,e⟩ := s.parts nd
  simp only [Shape.full,List.map_append]
  have outside (l : List P) (off : ∀ a ∈ l, s.inside a = false) :
      l.map (fun p => if s.inside p then x p else y p) = l.map y :=
    List.map_congr_left fun a ha => by simp [off a ha]
  have within (l : List P) (on : ∀ a ∈ l, s.inside a = true) :
      l.map (fun p => if s.inside p then x p else y p) = l.map x :=
    List.map_congr_left fun a ha => by simp [on a ha]
  rw [outside _ p,within _ u,outside _ g,within _ v,outside _ e]

def bitAt {m k} (s : Shape (Pos m k)) (r : Row) (c : Fin m) := s.inside ((r,c),0)
def flags {m k} (s : Shape (Pos m k)) (a : Cell m) :=
  (List.finRange (k+1)).map fun i => s.inside (a,i)
def mixed {m k} (s : Shape (Pos m k)) (a : Cell m) :=
  (flags s a).contains true && (flags s a).contains false
def guards {m k} (order : Row → List (Fin m)) (s : Shape (Pos m k)) :=
  (cells order).filter (mixed s)

theorem mixed_of_change {m k} (s : Shape (Pos m k)) (a : Cell m) (i : Fin (k+1))
    (diff : s.inside (a,i) ≠ s.inside (a,0)) : mixed s a = true := by
  have mem (j : Fin (k+1)) : s.inside (a,j) ∈ flags s a :=
    List.mem_map.mpr ⟨j,List.mem_finRange _,rfl⟩
  have x := mem i; have y := mem 0
  cases hi : s.inside (a,i) <;> cases hz : s.inside (a,0) <;> simp_all [mixed]

theorem guard_count {m k} (s : Shape (Pos m k)) (l : List (Cell m)) (prev : Bool) :
    (l.filter (mixed s)).length ≤ TreeAdjoiningLanguages.IntervalCuts.changes prev (l.flatMap (flags s)) := by
  induction l generalizing prev with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons,TreeAdjoiningLanguages.IntervalCuts.changes_append]
    have t := ih (TreeAdjoiningLanguages.IntervalCuts.lastBit prev (flags s a))
    by_cases h : mixed s a = true
    · have both : true ∈ flags s a ∧ false ∈ flags s a := by simpa [mixed] using h
      have := TreeAdjoiningLanguages.IntervalCuts.mixed_row_forces_change prev _ both.1 both.2
      simp only [List.filter_cons_of_pos h,List.length_cons]; omega
    · simp only [List.filter_cons_of_neg h]; omega

theorem guards_small {m k} {order : Row → List (Fin m)} (s : Shape (Pos m k))
    (full : s.full = positions k order) (nd : s.full.Nodup) : (guards order s).length ≤ 4 := by
  have pat := s.pattern nd
  rw [full] at pat
  have same : (cells order).flatMap (flags s) = (positions k order).map s.inside := by
    simp [positions,expand,List.map_flatMap,List.map_map,Function.comp_def]; rfl
  have b := guard_count s (cells order) false
  rw [same,pat] at b
  exact Nat.le_trans b (TreeAdjoiningLanguages.IntervalCuts.changes_of_intervals _ _)

theorem selected_marks {m k} (s : Shape (Pos m k)) (nd : s.full.Nodup) :
    ((s.full.filter marked).map s.inside).count true =
      TreeAdjoiningLanguages.InterchangeOccurrences.mass marked s.u s.v := by
  obtain ⟨p,u,g,v,e⟩ := s.parts nd
  have part (l : List (Pos m k)) (b : Bool) (eq : ∀ q ∈ l, s.inside q = b) :
      (l.filter marked).map s.inside = List.replicate (l.countP marked) b := by
    rw [List.countP_eq_length_filter,List.map_eq_replicate_iff]
    exact fun q hq => eq q (List.mem_filter.mp hq).1
  simp only [Shape.full,List.filter_append,List.map_append,List.count_append,
    part _ _ p,part _ _ u,part _ _ g,part _ _ v,part _ _ e]
  simp [TreeAdjoiningLanguages.InterchangeOccurrences.mass,List.count_replicate]

theorem sample_eq {m k} (order : Row → List (Fin m)) (s : Shape (Pos m k)) :
    ((positions k order).filter marked).map s.inside =
    TreeAdjoiningLanguages.IntervalCuts.traversal (List.finRange 5) order (bitAt s) := by
  rw [positions,marked_expand]
  simp [cells,expand,TreeAdjoiningLanguages.IntervalCuts.traversal,List.map_map,Function.comp_def,List.flatMap]; rfl

theorem bool_counts (l : List Bool) : l.count true + l.count false = l.length := by
  induction l with
  | nil => rfl
  | cons b l ih => cases b <;> simp at * <;> omega

theorem many_divided {m k} {order : Row → List (Fin m)}
    (visits : ∀ r, (order r).Perm (List.finRange m)) (s : Shape (Pos m k))
    (full : s.full = positions k order) (nd : s.full.Nodup)
    (lo : 2 * TreeAdjoiningLanguages.InterchangeOccurrences.mass marked s.u s.v ≤ 5*m)
    (hi : 5*m < 4 * TreeAdjoiningLanguages.InterchangeOccurrences.mass marked s.u s.v) :
    m < 4*(List.finRange m).countP (TreeAdjoiningLanguages.IntervalCuts.divided (List.finRange 5) (bitAt s)) := by
  have sample := sample_eq order s
  rw [← full] at sample
  have sampleSub := (List.filter_sublist (p := marked) (l := s.full)).map s.inside
  rw [sample,s.pattern nd] at sampleSub
  have b := TreeAdjoiningLanguages.IntervalCuts.marked_interval_bound (List.finRange 5) (List.finRange m) order (bitAt s)
    (fun r _ => visits r) _ 2 _ (by simp) (by decide) sampleSub
  have count := selected_marks s nd
  rw [sample] at count
  have total := bool_counts (TreeAdjoiningLanguages.IntervalCuts.traversal (List.finRange 5) order (bitAt s))
  have len : (TreeAdjoiningLanguages.IntervalCuts.traversal (List.finRange 5) order (bitAt s)).length = 5*m := by
    rw [← sample,List.length_map,full,positions,marked_expand,List.length_map,cells_length visits]
  rw [len] at total
  rw [List.length_finRange] at b
  omega

end TreeAdjoiningLanguages.InterchangeBound

