import InterchangeGeometry
import InterchangeCounting

namespace TreeAdjoiningLanguages.InterchangeBound
open TreeAdjoiningLanguages.InterchangeTable TreeAdjoiningLanguages.InterchangeOccurrences MullerSchupp.HeadSimulation MullerSchupp.GrammarDifferences TreeAdjoiningLanguages.MarkedSubstitution

def Accepts {N T} (h : HeadRules N T) (start : N) (w : List T) :=
  ∃ u v, Head h start u v ∧ u ++ v = w

variable {N T : Type} {m k : Nat} {h : HeadRules N T} {start : N}
variable (order : Row → List (Fin m)) (code : Row → Fin m → Bool → List T)
variable (width : ∀ r c b, (code r c b).length = k+1)

abbrev Parsed (x : Fin m → Bool) := Occurrence
  (preimage h (letters code width (fun _ => x))) start (positions k order)

def record {x : Fin m → Bool} (o : Parsed (h := h) (start := start) order code width x) :=
  let s := shapeOf o
  (o.name,s.sizes,(guards order s).map fun a => x a.2)

theorem same_record {x y : Fin m → Bool}
    (a : Parsed (h := h) (start := start) order code width x)
    (b : Parsed (h := h) (start := start) order code width y)
    (same : record order code width a = record order code width b) :
    a.name = b.name ∧ shapeOf a = shapeOf b ∧
      ∀ c ∈ guards order (shapeOf b), x c.2 = y c.2 := by
  simp only [record,Prod.mk.injEq] at same
  have sh := shape_eq (s := shapeOf a) (t := shapeOf b) (a.span.trans b.span.symm) same.2.1
  rw [sh] at same
  exact ⟨same.1,sh,List.map_inj_left.mp same.2.2⟩

theorem exchange {x y : Fin m → Bool}
    (a : Parsed (h := h) (start := start) order code width x)
    (b : Parsed (h := h) (start := start) order code width y)
    (visits : ∀ r, (order r).Perm (List.finRange m))
    (same : record order code width a = record order code width b) :
    Accepts h start (tableWord order code
      (hybridBit (fun r c i => (shapeOf b).inside ((r,c),i)) 0 x y)) := by
  obtain ⟨name,sh,agree⟩ := same_record order code width a b same
  let s := shapeOf b
  let ins := fun r c i => s.inside ((r,c),i)
  let letter := fun r c z i => letters code width (fun _ _ => z) ((r,c),i)
  let fx := letters code width (fun _ => x)
  let fy := letters code width (fun _ => y)
  have localEq (p : Pos m k) :
      (if s.inside p then fx p else fy p) =
        letters code width (hybridBit ins 0 x y) p := by
    apply hybrid_is_encoded ins 0 x y letter
    intro r c i diff
    apply agree (r,c)
    exact List.mem_filter.mpr ⟨all_cells visits _, mixed_of_change s _ _ diff⟩
  have nd : s.full.Nodup := by
    rw [show s.full = positions k order from b.span]
    exact expand_nodup (cells_nodup visits) (fun _ _ => List.nodup_finRange _)
  have ctx := project_context b.context
  have tree := project_head a.subtree
  rw [name,show a.u = b.u from congrArg Shape.u sh,show a.v = b.v from congrArg Shape.v sh] at tree
  obtain ⟨u,v,d,word⟩ := ctx.plug tree
  refine ⟨u,v,d,word.trans ?_⟩
  calc
    _ = s.full.map (fun p => if s.inside p then fx p else fy p) := (s.mixed_word nd fx fy).symm
    _ = s.full.map (letters code width (hybridBit ins 0 x y)) := List.map_congr_left fun p _ => localEq p
    _ = tableWord order code _ := by rw [show s.full = _ from b.span,positions_word]

theorem split_bits_equal {x y : Fin m → Bool}
    (a : Parsed (h := h) (start := start) order code width x)
    (b : Parsed (h := h) (start := start) order code width y)
    (visits : ∀ r, (order r).Perm (List.finRange m))
    (exactTable : ∀ bits, Accepts h start (tableWord order code bits) ↔ columnConstant bits)
    (same : record order code width a = record order code width b) (c : Fin m)
    (split : TreeAdjoiningLanguages.IntervalCuts.divided (List.finRange 5) (bitAt (shapeOf b)) c = true) : x c = y c := by
  have closed := (exactTable _).mp (exchange order code width a b visits same)
  have both : true ∈ TreeAdjoiningLanguages.IntervalCuts.columnBits (List.finRange 5) (bitAt (shapeOf b)) c ∧
      false ∈ TreeAdjoiningLanguages.IntervalCuts.columnBits (List.finRange 5) (bitAt (shapeOf b)) c := by
    simpa [TreeAdjoiningLanguages.IntervalCuts.divided] using split
  obtain ⟨ri,_,hi⟩ := List.mem_map.mp both.1
  obtain ⟨ro,_,ho⟩ := List.mem_map.mp both.2
  exact split_agrees _ 0 x y c ri ro hi ho ((closed ri c).trans (closed ro c).symm)

open TreeAdjoiningLanguages.InterchangeCounting
include width

/-- A valid five-row test in a binary head grammar has a polynomial record bound.
The exponent uses the ceiling of m/4.  No assumption is made about the parse chosen
for a diagonal word, cell crossings, fibers, or divided columns. -/
theorem interchange_bound (names : List N) (allNames : ∀ A, A ∈ names)
    (visits : ∀ r, (order r).Perm (List.finRange m))
    (exactTable : ∀ bits, Accepts h start (tableWord order code bits) ↔ columnConstant bits) :
    2^((m+3)/4) ≤ (31*names.length)*(5*m*(k+1)+1)^4 := by
  classical
  by_cases hm : m = 0
  · subst m
    have hn := List.length_pos_of_mem (allNames start)
    simp; omega
  have total : (positions k order).countP marked = 5*m := by
    rw [List.countP_eq_length_filter,positions,marked_expand,List.length_map,cells_length visits]
  have nd : (positions k order).Nodup :=
    expand_nodup (cells_nodup visits) (fun _ _ => List.nodup_finRange _)
  have size : (positions k order).length = 5*m*(k+1) := by
    rw [positions,expand_length (n := k+1) (fun _ _ => List.length_finRange),cells_length visits]
  let x := fun l : List Bool => readBits (m := m) l
  have bal (l : List Bool) : ∃ o : Parsed (h := h) (start := start) order code width (x l),
      2*TreeAdjoiningLanguages.InterchangeOccurrences.mass marked o.u o.v ≤ 5*m ∧ 5*m < 4*TreeAdjoiningLanguages.InterchangeOccurrences.mass marked o.u o.v := by
    have accepted := (exactTable (fun _ => x l)).mpr (fun _ _ => rfl)
    rw [← positions_word order code width] at accepted
    rw [← total]
    exact balanced _ _ _ accepted (by omega)
  let chosen := fun l => (bal l).choose
  let key := fun l => record order code width (chosen l)
  let maxLen := 5*m*(k+1)
  let bounds := List.range (maxLen+1)
  let shortWords := (List.range 5).flatMap cube
  let sizes := box bounds (box bounds (box bounds bounds))
  let keys := box names (box sizes shortWords)
  have keys_size : keys.length = (31*names.length)*(maxLen+1)^4 := by
    have guardLen : shortWords.length = 31 := by decide
    simp [keys,sizes,guardLen,bounds,Nat.pow_succ,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
  have cover (l : List Bool) : key l ∈ keys := by
    let s := shapeOf (chosen l)
    have full : s.full = positions k order := (chosen l).span
    have limit := congrArg List.length full
    simp only [Shape.full,List.length_append,size] at limit
    have gs := guards_small s full (full.symm ▸ nd)
    have within (n : Nat) (hb : n ≤ maxLen) : n ∈ bounds := List.mem_range.mpr (by omega)
    have a : s.pre.length ∈ bounds := within _ (by dsimp [maxLen]; omega)
    have b : s.u.length ∈ bounds := within _ (by dsimp [maxLen]; omega)
    have c : s.gap.length ∈ bounds := within _ (by dsimp [maxLen]; omega)
    have d : s.v.length ∈ bounds := within _ (by dsimp [maxLen]; omega)
    have g : ((guards order s).map fun a => x l a.2) ∈ shortWords := by
      apply List.mem_flatMap.mpr
      exact ⟨(guards order s).length,List.mem_range.mpr (by omega),(cube_mem _ _).mpr (by simp)⟩
    apply (box_mem _ _ _ _).mpr
    refine ⟨allNames _,(box_mem _ _ _ _).mpr ⟨?_,g⟩⟩
    exact (box_mem _ _ _ _).mpr ⟨a,(box_mem _ _ _ _).mpr ⟨b,(box_mem _ _ _ _).mpr ⟨c,d⟩⟩⟩
  let cut := (m+3)/4
  have fibers (z) : ((cube m).filter fun l => decide (key l = z)).length ≤ 2^(m-cut) := by
    let fiber := (cube m).filter fun l => decide (key l = z)
    change fiber.length ≤ _
    by_cases empty : fiber = []
    · simp [empty]
    obtain ⟨base,hbase⟩ := List.exists_mem_of_ne_nil fiber empty
    have baseKey : key base = z := of_decide_eq_true (List.mem_filter.mp hbase).2
    let s := shapeOf (chosen base)
    let divided := TreeAdjoiningLanguages.IntervalCuts.divided (List.finRange 5) (bitAt s)
    have lower : m < 4*(List.finRange m).countP divided := by
      have full : s.full = positions k order := (chosen base).span
      exact many_divided visits s full (full.symm ▸ nd) (bal base).choose_spec.1 (bal base).choose_spec.2
    let cs := template (List.finRange m) divided (x base)
    have free : cs.count none ≤ m-cut := by
      have h := template_free (List.finRange m) divided (x base)
      rw [List.length_finRange] at h
      change (template _ _ _).count none ≤ m-((m+3)/4)
      omega
    apply Nat.le_trans _ (Nat.pow_le_pow_right (n := 2) (by decide) free)
    apply record_capacity _ ((List.filter_sublist).nodup (cube_nodup m))
    intro l hl
    have mem := List.mem_filter.mp hl
    have hlen := (cube_mem _ _).mp mem.1
    have same : key l = key base := (of_decide_eq_true mem.2).trans baseKey.symm
    rw [← readBits_word l hlen]
    exact fits_template _ _ _ _ fun c _ hc =>
      split_bits_equal order code width (chosen l) (chosen base) visits exactTable same c hc
  have full := uniform_cover (cube m) (cube_nodup m) keys key (2^(m-cut))
    (fun l _ => cover l) (fun z _ => fibers z)
  rw [cube_length,keys_size] at full
  have add : cut+(m-cut) = m := by dsimp [cut]; omega
  have power : 2^cut * 2^(m-cut) = 2^m := by rw [← Nat.pow_add,add]
  exact Nat.le_of_mul_le_mul_right (power ▸ full) (Nat.pow_pos (by decide))

end TreeAdjoiningLanguages.InterchangeBound
