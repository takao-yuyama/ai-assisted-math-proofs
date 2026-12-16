import WNExchangeRunData

/-! Freezing either auxiliary leaves the original coefficient law and the
other auxiliary independent. These bounds use unconditional switch atoms
after freezing, and permit arbitrary outside-dependent targets inside the
smaller signed equation. -/
namespace WellNestedWordProblem.Exchange.PairLaw
open WellNestedWordProblem.Exchange.Box WellNestedWordProblem.Exchange.Atoms WellNestedWordProblem.Exchange.Probability WellNestedWordProblem.Exchange.RunData WellNestedWordProblem.Exchange.MiddleCoefficients
open WellNestedWordProblem.Exchange.Mixed WellNestedWordProblem.Exchange.Runs WellNestedWordProblem.Exchange.Switches WellNestedWordProblem.Exchange.SliceProbability WellNestedWordProblem.Exchange.SwitchProbability
open WellNestedWordProblem.Exchange.ChainRadius WellNestedWordProblem.Exchange.Radius WellNestedWordProblem.Exchange.Chain WellNestedWordProblem.Exchange.RandomEquation
variable {H X Y G T : Type} [Fintype H] [Fintype X] [Fintype Y] [Group G]

abbrev Pair (H X Y : Type) := H×X×Y
noncomputable def law (h : Law H) (p : Law X) (q : Law Y) := h.prod (p.prod q)

omit [Group G] in
theorem avg_swap (h : Law H) (p : Law X) (f : H→X→ℝ) :
    h.avg (fun i => p.avg (f i))=p.avg (fun x => h.avg (fun i => f i x)) := mean_swap _ _ f

omit [Group G] in
theorem fixed_right (h : Law H) (p : Law X) (q : Law Y) (F : Pair H X Y→G) (η : ℝ)
    (single : ∀y z, h.avg (fun s => chance p (fun x => F (s,x,y)=z))≤η) :
    Atom (law h p q) η F := by
  classical
  intro z
  simp only [mass,chance,law,avg_prod]
  let g (s : H) (x : X) (y : Y) : ℝ := if F (s,x,y)=z then 1 else 0
  change h.avg (fun s => p.avg (fun x => q.avg (g s x)))≤η
  have swap (s : H) := avg_swap p q (g s)
  simp only [swap]
  rw [avg_swap h q]
  exact chance_bound q η (fun y => single y z)

omit [Group G] in
theorem fixed_left (h : Law H) (p : Law X) (q : Law Y) (F : Pair H X Y→G) (η : ℝ)
    (single : ∀x z, h.avg (fun s => chance q (fun y => F (s,x,y)=z))≤η) :
    Atom (law h p q) η F := by
  classical
  intro z
  simp only [mass,chance,law,avg_prod]
  rw [avg_swap h p]
  exact chance_bound p η (fun x => single x z)

omit [Group G] in
theorem fixed_both (h : Law H) (p : Law X) (q : Law Y) (F : Pair H X Y→G) (η : ℝ)
    (each : ∀x y, Atom h η (fun s => F (s,x,y))) :
    Atom (law h p q) η F := by
  classical
  apply fixed_left; intro x z
  unfold chance
  rw [avg_swap h q]
  exact chance_bound q η (fun y => each x y z)

theorem gap (e : T→G) (h : Law H) (p : Law X) (q : Law Y) (u : X→G) (v : Y→G) (row : G)
    (d n : Nat) (δ η : ℝ) (order : δ≤η) (a b : Pick (H→G)) (sg : b.1.2= !a.1.2) (data : Gap e h d n δ a b)
    (R : Radius e n row) (U : ∀x,Radius e n (u x)) (V : ∀y,Radius e n (v y))
    (ou : Oracle e h p u d ((5*d+4)*(n+n)) δ η) (ov : Oracle e h q v d ((5*d+4)*(n+n)) δ η) :
    Atom (law h p q) η (fun t => connector (u t.2.1) row (v t.2.2) (a.1.1 t.1) (b.1.1 t.1) a.1.2 b.1.2 (lettersAt t.1 a.2)) := by
  by_cases empty : a.2=[]
  · apply fixed_both
    intro x y z
    have ne : a.1.2≠b.1.2 := by rw [sg]; cases a.1.2 <;> decide
    have est := internal_empty h δ (u x) (v y) row a.1.1 b.1.1 a.1.2 (data.adjacent empty ne) z
    simpa [empty,lettersAt,sg] using est.trans order
  · have sizes (t) (mem : t∈a.2) := mono (data.part.radius t mem) (Nat.le_add_right n n)
    cases sw : a.1.2
    · apply fixed_left; intro x z
      have est := internal_nonempty e h q v d n δ η false (u x) row a.1.1 b.1.1 a.2 empty data.part.length_le
        (U x) R sizes data.part.atom ov (fun _ => z)
      simpa only [sg,sw,Bool.not_false,Bool.false_eq_true,ite_false] using est
    · apply fixed_right; intro y z
      have est := internal_nonempty e h p u d n δ η true (v y) row a.1.1 b.1.1 a.2 empty data.part.length_le
        (V y) R sizes data.part.atom ou (fun _ => z)
      simpa only [sg,sw,Bool.not_true,ite_true] using est

theorem central (e : T→G) (h : Law H) (p : Law X) (q : Law Y) (u : X→G) (v : Y→G) (row : G) (left : H→G)
    (d n : Nat) (hd : 2≤d) (δ η : ℝ) (pre : List (Letter (H→G))) (a : Pick (H→G)) (data : Initial e h d n δ pre a)
    (R : Radius e n row) (V : ∀y,Radius e n (v y))
    (ou : Oracle e h p u d ((5*d+4)*(n+n)) δ η) (ov : Oracle e h q v d ((5*d+4)*(n+n)) δ η) :
    Atom (law h p q) η (fun t => (left t.1)⁻¹*WellNestedWordProblem.Exchange.Switches.central row (u t.2.1) (v t.2.2) (a.1.1 t.1) a.1.2 (lettersAt t.1 pre)) := by
  by_cases empty : initialSlots pre a.1.1 a.1.2=[]
  · have facts : pre=[] ∧ a.1.2=false := by cases sg : a.1.2 <;> simp_all [initialSlots]
    have width : n≤(5*d+4)*(n+n) := by nlinarith
    have est := ov (.step true a.1.1 (.end_ false)) hd ⟨mono data.head width,trivial⟩
      (by intro c mem; simp [switches,junction,first] at mem; simpa [mem] using data.exception facts.1 facts.2)
    apply fixed_left; intro x z
    have goal := central_exception h q v a.1.1 left η est row (u x) (fun _ => z)
    simpa [facts.1,facts.2,lettersAt] using goal
  · have bounds (t) (mem : t∈initialSlots pre a.1.1 a.1.2) := mono (data.part.radius t mem) (Nat.le_add_right n n)
    apply fixed_right; intro y z
    exact central_nonempty e h p u d n δ η a.1.2 (v y) row left a.1.1 pre empty data.part.length_le
      (V y) R bounds data.part.atom ou (fun _ => z)

#print axioms gap
#print axioms central
end WellNestedWordProblem.Exchange.PairLaw
