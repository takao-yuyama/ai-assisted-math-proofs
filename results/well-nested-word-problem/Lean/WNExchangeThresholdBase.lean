import WNExchangeChainEncoding
import WNExchangeThresholdPower

/-! The degree-one and degree-two bases of the uniform threshold
induction, for an arbitrary outside coefficient law and target. -/
namespace WellNestedWordProblem.Exchange.ThresholdBase
open WellNestedWordProblem.Exchange.Factorization WellNestedWordProblem.Exchange.UniformProducts WellNestedWordProblem.Exchange.Chain WellNestedWordProblem.Exchange.ChainRadius WellNestedWordProblem.Exchange.ChainEncoding
open WellNestedWordProblem.Exchange.Box WellNestedWordProblem.Exchange.Atoms WellNestedWordProblem.Exchange.SliceProbability WellNestedWordProblem.Exchange.ThresholdPower WellNestedWordProblem.Exchange.Commuting WellNestedWordProblem.Exchange.Mixed
open WellNestedWordProblem.Exchange.Radius WellNestedWordProblem.Exchange.RandomEquation
variable {G T : Type} [Group G]

def Holds (e : T→G) (d L P : Nat) := ∀K : ℝ,2≤K → ∀r : Nat,(r:ℝ)≤K →
  ∀ (H Y : Type) [Fintype H] [Fintype Y] [Nonempty Y] (h : Law H) (g : Y→G),
    Factors e L r ((K⁻¹)^P) Y g → ∀C : Chain (H→G), arity C≤d → All e r C →
    (∀c∈switches C,Atom h ((K⁻¹)^P) c) → Estimate h (uniform Y) g C K⁻¹

theorem uniform_prod (X Y : Type) [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y] :
    (uniform X).prod (uniform Y)=uniform (X×Y) := by
  apply law_ext; intro y
  simp [uniform,Law.prod,mul_comm]

theorem chance_equiv {X Y : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y] (E : X≃Y)
    (b : X→Prop) (c : Y→Prop) (equal : ∀x,b x↔c (E x)) : chance (uniform X) b=chance (uniform Y) c := by
  classical
  simpa only [chance,Function.comp_def,←equal] using uniform_equiv E (fun y => if c y then (1:ℝ) else 0)

theorem two_reads {Y : Type} {e : T→G} {r : Nat} {δ : ℝ} {g : Y→G} (z : Factors e 2 r δ Y g) (y : Y) :
    g y=z.factor 0 ((finTwoArrowEquiv _ (z.coords y)).1)*z.factor 1 ((finTwoArrowEquiv _ (z.coords y)).2) := by
  rw [z.reads]; simp [WellNestedWordProblem.Exchange.UniformProducts.product,List.ofFn_succ,finTwoArrowEquiv,piFinTwoEquiv]

theorem base_of_grid [Finite T] [Nonempty T] (e : T→G) (mark : T) (one : e mark=1)
    (gridLaw : WellNestedWordProblem.Exchange.Cells.GridLaw {w | WellNestedWordProblem.Exchange.Word.value e w=1}) :
    ∃P : Nat,0<P ∧ Holds e 2 2 P := by
  obtain ⟨s,c₁,k₁,D₁,sp,same⟩ := WellNestedWordProblem.Exchange.StageBase.equal_signs_of_grid e gridLaw
  obtain ⟨o,c₂,k₂,D₂,op,opp⟩ := WellNestedWordProblem.Exchange.StageBase.opposite_signs_of_grid e gridLaw
  obtain ⟨A₁,A⟩ := factor_bound k₁ D₁ (left c₁ (plus (const_bound 1) (left 2 (left 4 id_bound))))
  obtain ⟨A₂,B⟩ := factor_bound k₂ D₂ (left c₂ (plus (const_bound 1) (left 2 (left 2 (left 2 id_bound)))))
  let P := max (s+A₁) (o+A₂)+1
  refine ⟨P,Nat.zero_lt_succ _,?_⟩
  intro K large r R H Y _ _ _ h g z C size rad sw goal
  let δ := (K⁻¹)^P
  have δpos : 0≤δ := by dsimp [δ]; positivity
  have g_atom := atom z (by decide)
  cases C with
  | end_ b =>
    have t := WellNestedWordProblem.Exchange.StageBase.linear h (uniform Y) g b goal δ g_atom
    exact t.trans (by simpa [δ] using inverse_bound large (P:=1) (Q:=P) (by dsimp [P]; omega))
  | step b c t =>
    cases t with
    | step _ _ t =>
      have positive : 0<arity t := by cases t <;> simp [arity]
      simp [arity] at size; omega
    | end_ b' =>
      by_cases equal : b=b'
      · subst b'
        let X := z.domain
        let E := z.coords.trans (finTwoArrowEquiv X)
        have normal (i : H) := chance_equiv E
          (fun y => signed b (g y)*c i*signed b (g y)=goal i)
          (fun p => signed b (z.factor 0 p.1*z.factor 1 p.2)*c i*signed b (z.factor 0 p.1*z.factor 1 p.2)=goal i)
          (fun y => by rw [two_reads z y]; rfl)
        have est := same X X H (uniform X) (uniform X) h (z.factor 0) (z.factor 1) c goal b mark r δ one
          (z.bounded 0) (z.bounded 1) δpos (z.atoms 0) (z.atoms 1)
        rw [uniform_prod] at est
        change h.avg (fun i => chance (uniform Y) (fun y => signed b (g y)*c i*signed b (g y)=goal i))≤_
        simp_rw [normal]
        apply absorb large sp (avg_pos _ (fun _ => avg_pos _ (fun _ => by split <;> norm_num))) δpos (P:=P) (b:=A₁) ?_ ?_ le_rfl
        · exact (Nat.le_max_left _ _).trans (Nat.le_succ _)
        · exact est.trans (mul_le_mul_of_nonneg_right (A K large r R) δpos)
      · have flip : b'= !b := (by decide : ∀u v : Bool,u≠v → v= !u) _ _ equal
        subst b'
        have cs : Atom h δ c := sw c (by cases b <;> simp [switches,junction,first])
        have est := opp Y H (uniform Y) h g c goal b mark (2*r) δ one (radius z)
          (fun i => (rad.1 i).mono (by omega)) δpos g_atom cs
        apply absorb large op (avg_pos _ (fun _ => avg_pos _ (fun _ => by split <;> norm_num))) δpos (P:=P) (b:=A₂) ?_ ?_ le_rfl
        · exact (Nat.le_max_right _ _).trans (Nat.le_succ _)
        · exact est.trans (mul_le_mul_of_nonneg_right (B K large r R) δpos)

theorem base [Finite T] [Nonempty T] (e : T→G) (mark : T) (one : e mark=1)
    (wp : WellNestedMCFG.IsWellNestedMCFL {w | WellNestedWordProblem.Exchange.Word.value e w=1}) :
    ∃P : Nat,0<P ∧ Holds e 2 2 P :=
  base_of_grid e mark one (WellNestedWordProblem.Exchange.Cells.grid_law wp)

#print axioms base
end WellNestedWordProblem.Exchange.ThresholdBase
