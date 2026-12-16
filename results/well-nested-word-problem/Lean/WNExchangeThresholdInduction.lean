import WNExchangeThresholdShape

/-! The simultaneous induction over all signed chains of bounded degree.
A common multiple of the finitely many role counts works for every sign
pattern. Coarser consecutive blocks keep their atom bounds. -/
namespace WellNestedWordProblem.Exchange.ThresholdInduction
open WellNestedWordProblem.Exchange.Factorization WellNestedWordProblem.Exchange.UniformProducts WellNestedWordProblem.Exchange.Chain WellNestedWordProblem.Exchange.ChainRadius WellNestedWordProblem.Exchange.ChainEncoding
open WellNestedWordProblem.Exchange.Box WellNestedWordProblem.Exchange.Atoms WellNestedWordProblem.Exchange.SliceProbability WellNestedWordProblem.Exchange.ThresholdPower WellNestedWordProblem.Exchange.Mixed
open WellNestedWordProblem.Exchange.Radius WellNestedWordProblem.Exchange.RandomEquation WellNestedWordProblem.Exchange.ThresholdBase WellNestedWordProblem.Exchange.ThresholdShape WellNestedWordProblem.Exchange.AtNormalForm
variable {G T : Type} [Group G]

theorem refit {e : T→G} {N L q P : Nat} (pos : 0<N) (lpos : 0<L) (div : L∣N) (qle : q≤P)
    {K : ℝ} (large : 2≤K) {r : Nat} (small : (r:ℝ)≤K) {Y : Type} {f : Y→G}
    (z : Factors e N r ((K⁻¹)^((N+1)*P)) Y f) :
    ∃ K' : ℝ, K≤K' ∧ (N*r : Nat)≤K' ∧ (K⁻¹)^((N+1)*P)≤(K'⁻¹)^q ∧ Nonempty (Factors e L (N*r) ((K'⁻¹)^q) Y f) := by
  obtain ⟨t,eq⟩ := div
  have tpos : 0<t := by cases t <;> simp_all
  have tlo : t≤N := eq ▸ Nat.le_mul_of_pos_left _ lpos
  let K' := K^(N+1)
  have up : K≤K' := by simpa only [pow_one] using pow_le_pow_right₀ (by linarith : 1≤K) (show 1≤N+1 by omega)
  have nr : (N:ℝ)≤K^N := (show (N:ℝ)≤(2:ℝ)^N by exact_mod_cast Nat.le_of_lt (Nat.lt_two_pow_self)).trans
    (pow_le_pow_left₀ (by norm_num) large _)
  have small' : (N*r : Nat)≤K' := by
    rw [Nat.cast_mul]; exact mul_le_mul nr small (by positivity) (pow_nonneg (by linarith) _)
  have sizes : (K⁻¹)^((N+1)*P)≤(K'⁻¹)^q := by
    have a := inverse_bound large (Nat.mul_le_mul_left (N+1) qle)
    simpa only [K',inv_pow,pow_mul] using a
  have pres := merge (cast (congrArg (fun n => Factors e n r ((K⁻¹)^((N+1)*P)) Y f) eq) z) tpos
  exact ⟨K',up,small',sizes,⟨weaken pres (Nat.mul_le_mul_right r tlo) sizes⟩⟩

theorem lift_holds {e : T→G} {d N L q P : Nat} (pos : 0<N) (lpos : 0<L) (div : L∣N) (qle : q≤P)
    (h : Holds e d L q) : Holds e d N ((N+1)*P) := by
  intro K large r rle H Y _ _ _ s f z C deg rad atoms target
  obtain ⟨K',up,size,rare,⟨rep⟩⟩ := refit pos lpos div qle large rle z
  have rge := Nat.le_mul_of_pos_left r pos
  exact (h K' (large.trans up) _ size H Y s f rep C deg (all_mono rad rge)
    (fun c mem x => (atoms c mem x).trans rare) target).trans (inv_anti₀ (by linarith) up)

theorem lift_shape {e : T→G} {d N L q P : Nat} {sg : Fin d→Bool} (pos : 0<N) (lpos : 0<L) (div : L∣N) (qle : q≤P)
    (h : Shape e sg L q) : Shape e sg N ((N+1)*P) := by
  intro K large r rle H Y _ _ _ s f z first cf target fr cr atoms
  obtain ⟨K',up,size,rare,⟨rep⟩⟩ := refit pos lpos div qle large rle z
  have rge := Nat.le_mul_of_pos_left r pos
  exact (h K' (large.trans up) _ size H Y s f rep first cf target (fun i => (fr i).mono rge)
    (fun i j => (cr i j).mono rge) (fun c mem x => (atoms c mem x).trans rare)).trans (inv_anti₀ (by linarith) up)

theorem positive {e : T→G} {d L P : Nat} (shapes : ∀sg : Fin d→Bool,Shape e sg L P) (K : ℝ) (large : 2≤K) (r : Nat) (rle : (r:ℝ)≤K)
    (H Y : Type) [Fintype H] [Fintype Y] [Nonempty Y] (h : Law H) (g : Y→G) (z : Factors e L r ((K⁻¹)^P) Y g)
    (C : Chain (H→G)) (deg : arity C=d+1) (head : first C=true) (rad : All e r C) (atoms : ∀c∈switches C,Atom h ((K⁻¹)^P) c) :
    Estimate h (uniform Y) g C K⁻¹ := by
  obtain ⟨sg,first,cf,shape⟩ := encoded C deg head
  have sz := slot_bound C rad
  rw [shape] at sz
  have fr (i) := sz (true,first) (by simp [originalSlots]) i
  have cr (i : H) (j : Fin d) := sz (sg j,fun h => cf h j) (by simp [originalSlots,WellNestedWordProblem.Exchange.IndexedCoefficients.original]; exact Or.inr ⟨j,rfl,rfl⟩) i
  have sw (c) (mem : c∈WellNestedWordProblem.Exchange.OriginalSwitches.original (originalSlots first cf sg)) : Atom h ((K⁻¹)^P) c.2 := by
    apply atoms
    rw [←slot_switches,shape]; exact List.mem_map_of_mem (f:=Prod.snd) mem
  intro target
  have result := shapes sg K large r rle H Y h g z first cf target fr cr sw
  have eq (i : H) (x : G) : equation ((true,first i)::WellNestedWordProblem.Exchange.IndexedCoefficients.original sg (cf i)) x=run x (point i C) := by
    have match_ := slot_read C i x
    rw [shape] at match_
    simpa [originalSlots,WellNestedWordProblem.Exchange.IndexedCoefficients.original,List.map_ofFn,Function.comp_def] using match_
  simpa only [eq] using result

theorem successor_of_reductions (e:T→G) (d L P:Nat) (hL:0<L) (hP:0<P)
    (ih:Holds e d L P) (steps:∀sg,WellNestedWordProblem.Exchange.DegreeStep.LawOfReduction e d sg) :
    ∃N Q:Nat,0<N ∧ 0<Q ∧ Holds e (d+1) N Q := by
  classical
  choose l q lp qp shape using fun sg=>from_reduction e d L P hL hP ih sg (steps sg)
  let N := L*(∏sg,l sg)
  let Q := max P (Finset.univ.sup q)
  have npos : 0<N := Nat.mul_pos hL (Finset.prod_pos (fun sg _ => lp sg))
  have qpos : 0<Q := hP.trans_le (Nat.le_max_left ..)
  have old := lift_holds (P:=Q) npos hL (dvd_mul_right L _) (Nat.le_max_left P _) ih
  have shapes (sg : Fin d→Bool) : Shape e sg N ((N+1)*Q) :=
    lift_shape npos (lp sg) ((Finset.dvd_prod_of_mem _ (Finset.mem_univ sg)).trans (dvd_mul_left _ L))
      ((Finset.le_sup (Finset.mem_univ sg)).trans (Nat.le_max_right P _)) (shape sg)
  refine ⟨N,(N+1)*Q,npos,Nat.mul_pos (Nat.zero_lt_succ _) qpos,?_⟩
  intro K large r rle H Y _ _ _ h f z C deg rad atoms
  by_cases small : arity C≤d
  · exact old K large r rle H Y h f z C small rad atoms
  · have eq : arity C=d+1 := by omega
    cases sign : first C
    · have pos := positive shapes K large r rle H Y h (fun y => (f y)⁻¹) (inverted z) (flip C) (by simpa [flip_arity] using eq)
        (by simp [flip_first,sign]) (flip_bound C rad) (by simpa [flip_switches] using atoms)
      intro target; simpa only [flip_run] using pos target
    · exact positive shapes K large r rle H Y h f z C eq sign rad atoms

theorem successor [Finite T] [Nonempty T] (e : T→G) (mark : T) (one : e mark=1)
    (wp : WellNestedMCFG.IsWellNestedMCFL {w | WellNestedWordProblem.Exchange.Word.value e w=1})
    (d L P : Nat) (hd : 2≤d) (hL : 0<L) (hP : 0<P) (ih : Holds e d L P) :
    ∃N Q : Nat,0<N ∧ 0<Q ∧ Holds e (d+1) N Q :=
  successor_of_reductions e d L P hL hP ih (WellNestedWordProblem.Exchange.DegreeStep.law_of_grammar e mark one wp d hd)

theorem all_degrees_of_reductions (e:T→G) (baseCase:∃P:Nat,0<P ∧ Holds e 2 2 P)
    (steps:∀d:Nat,2≤d→∀sg,WellNestedWordProblem.Exchange.DegreeStep.LawOfReduction e d sg) (k:Nat) :
    ∃L P:Nat,0<L ∧ 0<P ∧ Holds e (k+2) L P := by
  induction k with
  | zero =>
    obtain ⟨P,pos,h⟩ := baseCase
    exact ⟨2,P,by decide,pos,h⟩
  | succ k ih =>
    obtain ⟨L,P,lpos,ppos,h⟩ := ih
    exact successor_of_reductions e (k+2) L P lpos ppos h (steps _ (by omega))

theorem all_degrees [Finite T] [Nonempty T] (e : T→G) (mark : T) (one : e mark=1)
    (wp : WellNestedMCFG.IsWellNestedMCFL {w | WellNestedWordProblem.Exchange.Word.value e w=1}) (k : Nat) :
    ∃L P : Nat,0<L ∧ 0<P ∧ Holds e (k+2) L P :=
  all_degrees_of_reductions e (WellNestedWordProblem.Exchange.ThresholdBase.base e mark one wp)
    (WellNestedWordProblem.Exchange.DegreeStep.law_of_grammar e mark one wp) k

#print axioms all_degrees
end WellNestedWordProblem.Exchange.ThresholdInduction
