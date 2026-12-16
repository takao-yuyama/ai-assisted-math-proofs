import Mathlib.Tactic

/-! Endpoint control when the positive width of a tuple is passed to one
child. If the number of positive components stays constant, no interior
endpoint can appear in the child's tuple. -/
namespace WNPlane.SyllableSpans
abbrev Span := ℕ×ℕ
def weight (s : Span) := s.2-s.1
def tick (s : Span) := if s.1<s.2 then 1 else 0
def amount (f : Span→ℕ) (row : List Span) := (row.map f).sum
def Ends (xs : List Span) (b : ℕ) := ∃s∈xs,b=s.1 ∨ b=s.2

inductive Layout : ℕ→ℕ→List Span→Prop
  | nil (a : ℕ) : Layout a a []
  | cons {a b c ps} (starts : a≤b) (tail : Layout b c ps) : Layout a c ((a,b)::ps)

theorem Layout.le {a b : ℕ} {ps : List Span} (h : Layout a b ps) : a≤b := by
  induction h with | nil => rfl | cons step _ ih => exact step.trans ih

theorem Layout.sum {a b : ℕ} {ps : List Span} (h : Layout a b ps) : amount weight ps=b-a := by
  induction h with
  | nil => simp [amount]
  | cons h t ih =>
    have ordered := t.le
    change _ - _ + amount weight _ = _
    omega

theorem Layout.tick_le {a b : ℕ} {ps : List Span} (h : Layout a b ps) : tick (a,b)≤amount tick ps := by
  induction h with
  | nil => simp [tick,amount]
  | @cons a b c ps step t ih =>
    change tick (a,c)≤tick (a,b)+amount tick ps
    dsimp [tick] at ih ⊢
    split_ifs at * <;> omega

private theorem zero_end {a b : ℕ} {ps : List Span} (h : Layout a b ps) (zero : amount tick ps=0) :
    a=b ∧ ∀x,Ends ps x→x=a := by
  have eq : a=b := by
    have le := h.tick_le
    have order := h.le
    simp [tick,zero] at le
    omega
  refine ⟨eq,?_⟩
  induction h with
  | nil => intro x impossible; simp [Ends] at impossible
  | @cons a b c ps step t ih =>
    have sub := t.le
    have ab : a=b := by omega
    subst b
    have small : amount tick ps=0 := by simpa [amount,tick] using zero
    intro x hx
    obtain ⟨s,hs,hx⟩ := hx
    rcases List.mem_cons.mp hs with rfl|hs
    · exact hx.elim id id
    · exact ih small eq x ⟨_,hs,hx⟩

theorem Layout.one_end {a b : ℕ} {ps : List Span} (h : Layout a b ps)
    (one : amount tick ps≤1) : ∀x,Ends ps x→x=a ∨ x=b := by
  induction h with
  | nil => intro x impossible; simp [Ends] at impossible
  | @cons a b c ps step t ih =>
    intro x hx
    obtain ⟨s,hs,hx⟩ := hx
    have box : tick (a,b)+amount tick ps≤1 := one
    by_cases same : a=b
    · subst b
      have small : amount tick ps≤1 := by simpa [tick] using box
      rcases List.mem_cons.mp hs with rfl|ht
      · exact Or.inl (hx.elim id id)
      · exact ih small _ ⟨_,ht,hx⟩
    · have lt : a<b := by omega
      have zero : amount tick ps=0 := by simp [tick,lt] at box; omega
      have tail := zero_end t zero
      rcases List.mem_cons.mp hs with rfl|ht
      · exact hx.imp_right (fun e => e.trans tail.1)
      · exact Or.inr ((tail.2 x ⟨_,ht,hx⟩).trans tail.1)

inductive Rows : List Span→List (List Span)→Prop
  | nil : Rows [] []
  | cons {a b p ps rows} (row : Layout a b p) (rest : Rows ps rows) : Rows ((a,b)::ps) (p::rows)

private theorem amount_append (f : Span→ℕ) (x y : List Span) : amount f (x++y)=amount f x+amount f y := by
  simp [amount]

theorem Rows.count {ps : List Span} {rows : List (List Span)} (h : Rows ps rows) :
    amount tick ps≤amount tick rows.flatten := by
  induction h with
  | nil => rfl
  | cons row rest ih =>
    simp only [List.flatten_cons,amount_append]
    exact Nat.add_le_add row.tick_le ih

theorem Rows.ends {ps : List Span} {rows : List (List Span)} (h : Rows ps rows)
    (stable : amount tick ps=amount tick rows.flatten) : ∀x,Ends rows.flatten x→Ends ps x := by
  induction h with
  | nil => exact fun _ h => h
  | @cons a b p ps rows row rest ih =>
    have lim := rest.count
    have cur := row.tick_le
    have add : tick (a,b)+amount tick ps=amount tick p+amount tick rows.flatten := by
      simpa only [List.flatten_cons,amount,List.map_cons,List.sum_cons,List.map_append,List.sum_append] using stable
    have same : amount tick ps=amount tick rows.flatten := by omega
    have small : amount tick p≤1 := by
      have k : tick (a,b)≤1 := by simp [tick]; split <;> omega
      omega
    intro x hx
    obtain ⟨s,hs,which⟩ := hx
    rcases List.mem_append.mp hs with hp|hr
    · exact ⟨(a,b),List.mem_cons_self,row.one_end small x ⟨_,hp,which⟩⟩
    · obtain ⟨s,hs,w⟩ := ih same x ⟨_,hr,which⟩
      exact ⟨s,List.mem_cons_of_mem _ hs,w⟩

/-- A row is fully consumed by the indicated child in positive width.
Unselected pieces have no positive jump. They include terminals and the
other children's components. -/
structure Child (parent child : List Span) where
  rows : List (List Span)
  layout : Rows parent rows
  omitted : List Span
  perm : rows.flatten.Perm (child++omitted)
  zero : ∀s∈omitted,tick s=0

theorem Rows.mass {p : List Span} {rows : List (List Span)} (h : Rows p rows) :
    amount weight p=amount weight rows.flatten := by
  induction h with
  | nil => rfl
  | cons row rest ih =>
    simp only [List.flatten_cons,amount_append]
    change weight _+amount weight _=_
    rw [row.sum,ih]; rfl

def childOfEqual {p c extra : List Span} {rows : List (List Span)}
    (layout : Rows p rows) (split : rows.flatten.Perm (c++extra)) (eq : amount weight p=amount weight c) :
    Child p c := by
  refine ⟨rows,layout,extra,split,?_⟩
  have v := (split.map weight).sum_eq
  change amount weight rows.flatten = amount weight (c++extra) at v
  rw [←layout.mass,amount_append,eq] at v
  have z : amount weight extra=0 := by omega
  intro s hs
  have h := List.sum_eq_zero_iff.mp z (weight s) (List.mem_map.mpr ⟨s,hs,rfl⟩)
  simp [weight,tick] at h ⊢
  omega

theorem Child.count {p c : List Span} (h : Child p c) : amount tick p≤amount tick c := by
  have discarded : amount tick h.omitted=0 := List.sum_eq_zero_iff.mpr (by
    intro x hx; obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hx; exact h.zero s hs)
  have total := (h.perm.map tick).sum_eq
  change amount tick h.rows.flatten=amount tick (c++h.omitted) at total
  rw [amount_append,discarded,Nat.add_zero] at total
  exact h.layout.count.trans_eq total

theorem Child.ends {p c : List Span} (h : Child p c) (stable : amount tick p=amount tick c) :
    ∀x,Ends c x→Ends p x := by
  have discarded : amount tick h.omitted=0 := List.sum_eq_zero_iff.mpr (by
    intro x hx; obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hx; exact h.zero s hs)
  have total := (h.perm.map tick).sum_eq
  change amount tick h.rows.flatten=amount tick (c++h.omitted) at total
  rw [amount_append,discarded,Nat.add_zero] at total
  intro x hx
  obtain ⟨s,hs,e⟩ := hx
  exact h.layout.ends (stable.trans total.symm) x ⟨s,h.perm.mem_iff.mpr (List.mem_append_left _ hs),e⟩

#print axioms Child.ends
end WNPlane.SyllableSpans
