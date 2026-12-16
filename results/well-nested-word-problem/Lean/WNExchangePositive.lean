import WNExchangePeriodicCells
import WNExchangeMixed

/-! Converting a clean period-relative slice into a positive one-variable
polynomial, uniformly for every choice of the selected cell. -/
namespace WellNestedWordProblem.Exchange.Positive
open WellNestedWordProblem.Exchange.PeriodicCells WellNestedWordProblem.Exchange.Period WellNestedWordProblem.Exchange.Mixed WellNestedWordProblem.Exchange.Word
open WellNestedWordProblem.ThreeTree.Grammar (holes plug)
variable {X T G : Type} [Group G]

theorem has_head {R w a l c : Nat} :
    c ∈ heads R w (a,l) ↔ ∃ i, a≤i ∧ i<a+l ∧ i%w=0 ∧ i%R=c := by
  constructor
  · intro h
    obtain ⟨i,hi,rc⟩ := List.mem_map.mp h
    obtain ⟨inside,aligned⟩ := List.mem_filter.mp hi
    obtain ⟨j,hj,eq⟩ := List.mem_range'.mp inside
    simp only [Nat.one_mul] at eq
    exact ⟨i,by omega,by omega,by simpa using aligned,rc⟩
  · rintro ⟨i,lo,up,mark,c'⟩
    apply List.mem_map.mpr
    exact ⟨i,List.mem_filter.mpr ⟨List.mem_range'.mpr ⟨i-a,by omega,by simp; omega⟩,by simp [mark]⟩,c'⟩

private theorem unique_phase {a l R i j : Nat} (hl : l≤R) (i₀ : a≤i) (i₁ : i<a+l)
    (j₀ : a≤j) (j₁ : j<a+l) (same : i%R=j%R) : i=j := by
  have one : a+(i-a)=i := by omega
  have two : a+(j-a)=j := by omega
  have he : i-a ≡ j-a [MOD R] := Nat.ModEq.add_left_cancel' a (by simpa only [one,two,Nat.ModEq] using same)
  have hi : i-a<R := by omega
  have hj : j-a<R := by omega
  simp only [Nat.ModEq,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] at he
  omega

private theorem fixed_segment (f g : Nat → T) (a n : Nat)
    (agree : ∀ i, a≤i → i<a+n → f i = g i) : segment f a n = segment g a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    simp only [WellNestedWordProblem.Exchange.Period.segment,List.cons.injEq]
    exact ⟨agree a (by omega) (by omega),ih _ (fun i hi hj => agree i (by omega) (by omega))⟩

private theorem start_of_cell (w n : Nat) (aligned : n%w=0) : base w n=n := by
  simpa [base,aligned,Nat.mul_comm] using Nat.mod_add_div n w

def cost (len : G → Nat) (P : List (Symbol G)) :=
  (P.map (fun | .const g => len g | .var _ => 0)).sum

omit [Group G] in
private theorem cost_append (len : G → Nat) (P Q : List (Symbol G)) :
    cost len (P++Q) = cost len P + cost len Q := by simp [cost]

theorem slice (e : T → G) (len : G → Nat) (norm : ∀ u, len (value e u) ≤ u.length) (R w a l c : Nat) (hw : 0<w) (short : l≤R)
    (enter : column R w a ≠ c) (leave : column R w (a+l) ≠ c)
    (letter : X → Nat → T) (x₀ : X) (sample : X → G)
    (frozen : ∀ x i, column R w i ≠ c → letter x i = letter x₀ i)
    (whole : ∀ x i, i%w=0 → i%R=c → value e (segment (letter x) i w) = sample x) :
    ∃ P : List (Symbol G), Symbol.var false ∉ P ∧ degree P = (heads R w (a,l)).count c ∧
      cost len P ≤ l ∧ ∀ x, WellNestedWordProblem.Exchange.Mixed.read (sample x) P = value e (segment (letter x) a l) := by
  classical
  have head_of (i : Nat) (lo : a≤i) (up : i<a+l) (hc : column R w i=c) :
      a≤base w i ∧ base w i<a+l ∧ base w i%w=0 ∧ base w i%R=c := by
    obtain ⟨s,t⟩ := uncut hw lo up hc enter leave
    exact ⟨s,by omega,by simp [base],hc⟩
  by_cases has : c∈heads R w (a,l)
  · obtain ⟨i,lo,up,mark,atc⟩ := has_head.mp has
    have baseI := start_of_cell w i mark
    have ci : column R w i=c := by simpa [column,baseI] using atc
    have endI : i+w≤a+l := by simpa [baseI] using (uncut hw lo up ci enter leave).2
    have core (j : Nat) (jlo : a≤j) (jup : j<a+l) (hc : column R w j = c) :
        i≤j ∧ j<i+w := by
      obtain ⟨s,t,_,rc⟩ := head_of j jlo jup hc
      have eq := unique_phase short s t lo up (rc.trans atc.symm)
      exact ⟨eq ▸ Nat.div_mul_le_self j w,by
        rw [←eq]; simpa [base,Nat.mul_comm,Nat.mul_add] using Nat.lt_mul_div_succ j hw⟩
    let pre := i-a
    let post := a+l-(i+w)
    let A := value e (segment (letter x₀) a pre)
    let B := value e (segment (letter x₀) (i+w) post)
    have cnt := List.nodup_iff_count_le_one.mp (no_repeats (w:=w) (a,l) short) c
    have pos := List.count_pos_iff.mpr has
    have aBound : len A ≤ pre := by simpa [A] using norm (segment (letter x₀) a pre)
    have bBound : len B ≤ post := by simpa [B] using norm (segment (letter x₀) (i+w) post)
    refine ⟨[.const A,.var true,.const B],by simp,by simp [degree]; omega,?_,?_⟩
    · simp [cost]; dsimp [pre,post] at aBound bBound; omega
    intro x
    have first := fixed_segment (letter x) (letter x₀) a pre (fun j hj endj => frozen _ _
      (fun h => by have := (core j hj (by dsimp [pre] at endj; omega) h).1; dsimp [pre] at endj; omega))
    have last := fixed_segment (letter x) (letter x₀) (i+w) post (fun j hj endj => frozen _ _
      (fun h => by have := (core j (by omega) (by dsimp [post] at endj; omega) h).2; omega))
    have start : a+pre=i := by dsimp [pre]; omega
    rw [show l=pre+(w+post) by dsimp [pre,post]; omega,segment_add,segment_add,start,
      first,last,value_append,value_append,whole x i mark atc]
    simp [WellNestedWordProblem.Exchange.Mixed.read,atom,signed,A,B]
  · have all (x : X) : segment (letter x) a l = segment (letter x₀) a l := by
      apply fixed_segment
      intro i lo up
      exact frozen _ _ (fun h => has (has_head.mpr ⟨base w i,head_of i lo up h⟩))
    refine ⟨[.const (value e (segment (letter x₀) a l))],by simp,by simpa only [degree,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,Nat.zero_add] using (List.count_eq_zero.mpr has).symm,by simpa [cost] using norm (segment (letter x₀) a l),?_⟩
    intro x
    simp [WellNestedWordProblem.Exchange.Mixed.read,atom,all x]

/-- Combining the fixed outside letters and all its live components gives
one fixed positive polynomial, valid on the entire conditional sample space.
Only the chosen cell may change. -/
theorem template (e : T → G) (len : G → Nat) (norm : ∀ u, len (value e u) ≤ u.length) (R w c : Nat) (hw : 0<w)
    (ctx : WellNestedWordProblem.ThreeTree.Grammar.Context T) (spans : Nat → Span)
    (valid : ∀ j∈WellNestedWordProblem.ThreeTree.Grammar.holes ctx, (spans j).2 ≤ R ∧
      column R w (spans j).1 ≠ c ∧ column R w ((spans j).1 + (spans j).2) ≠ c)
    (letter : X → Nat → T) (x₀ : X) (sample : X → G)
    (frozen : ∀ x i, column R w i ≠ c → letter x i = letter x₀ i)
    (whole : ∀ x i, i%w=0 → i%R=c → value e (segment (letter x) i w) = sample x) :
    ∃ P : List (Symbol G), Symbol.var false ∉ P ∧
      degree P = ((WellNestedWordProblem.ThreeTree.Grammar.holes ctx).flatMap (fun j => heads R w (spans j))).count c ∧
      cost len P ≤ ctx.length + ((holes ctx).map (fun j => (spans j).2)).sum ∧
      ∀ x, WellNestedWordProblem.Exchange.Mixed.read (sample x) P = value e (WellNestedWordProblem.ThreeTree.Grammar.plug ctx
        (fun j => segment (letter x) (spans j).1 (spans j).2)) := by
  induction ctx with
  | nil => exact ⟨[],by simp,rfl,by simp [cost,holes],fun _ => rfl⟩
  | cons a tail ih =>
    have sub (j : Nat) (hj : j∈holes tail) : j∈holes (a::tail) := by
      cases a <;> simp_all [holes]
    obtain ⟨Q,qp,qd,qb,qe⟩ := ih (fun j hj => valid j (sub j hj))
    cases a with
    | inl t =>
      have single : len (e t) ≤ 1 := by simpa [value] using norm [t]
      refine ⟨.const (e t)::Q,by simpa using qp,by simpa [degree,holes] using qd,?_,
        fun x => by simpa [WellNestedWordProblem.Exchange.Mixed.read,atom,plug,WellNestedWordProblem.Exchange.Word.value] using (congrArg (fun g : G => e t*g) (qe x))⟩
      simp [cost,holes] at qb ⊢; omega
    | inr j =>
      obtain ⟨short,first,last⟩ := valid j (by simp [holes])
      obtain ⟨P,pp,pd,pb,pe⟩ :=
        slice e len norm R w (spans j).1 (spans j).2 c hw short first last letter x₀ sample frozen whole
      refine ⟨P++Q,by simp [pp,qp],?_,?_,?_⟩
      · simp only [holes,List.filterMap_cons,List.flatMap_cons,List.count_append,
          degree_append] at qd ⊢
        exact congrArg₂ (·+·) pd qd
      · simp [cost_append,holes] at qb ⊢; omega
      · intro x
        rw [show WellNestedWordProblem.Exchange.Mixed.read (sample x) (P++Q) = WellNestedWordProblem.Exchange.Mixed.read (sample x) P *
          WellNestedWordProblem.Exchange.Mixed.read (sample x) Q by simp [WellNestedWordProblem.Exchange.Mixed.read],pe,qe]
        simp [plug,WellNestedWordProblem.Exchange.Word.value]

#print axioms template
#print axioms slice
end WellNestedWordProblem.Exchange.Positive
