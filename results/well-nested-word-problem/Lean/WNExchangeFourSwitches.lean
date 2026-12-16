import WNExchangePairLaw

/-! All sign changes in the two resampled auxiliary pairs obey the smaller-
degree estimate, including the central junction and inverse-order half. -/
namespace WellNestedWordProblem.Exchange.FourSwitches
open WellNestedWordProblem.Exchange.Box WellNestedWordProblem.Exchange.Atoms WellNestedWordProblem.Exchange.Probability WellNestedWordProblem.Exchange.RunData WellNestedWordProblem.Exchange.MiddleCoefficients
open WellNestedWordProblem.Exchange.Mixed WellNestedWordProblem.Exchange.Runs WellNestedWordProblem.Exchange.Switches WellNestedWordProblem.Exchange.SliceProbability WellNestedWordProblem.Exchange.SwitchProbability
open WellNestedWordProblem.Exchange.ChainRadius WellNestedWordProblem.Exchange.Radius WellNestedWordProblem.Exchange.Chain WellNestedWordProblem.Exchange.RandomEquation WellNestedWordProblem.Exchange.RunsMap
open WellNestedWordProblem.Exchange.NormalizedReduction
variable {H X Y G T D : Type} [Fintype H] [Fintype X] [Fintype Y] [Group G]

def pull (φ : D→H) (c : H→G) : D→G := fun w => c (φ w)

omit [Fintype H] in
theorem constants_at (φ : D→H) (u row v : D→G) (xs : List (Letter (H→G))) (w : D) :
    constants u row v (xs.map (letter (pull φ))) w=constants (u w) (row w) (v w) (lettersAt (φ w) xs) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨c,b⟩ := a
    change _ * constants u row v (xs.map (letter (pull φ))) w=_*constants (u w) (row w) (v w) (lettersAt (φ w) xs)
    rw [ih]; cases b <;> rfl

omit [Fintype H] in
theorem connector_at (φ : D→H) (u row v : D→G) (c c' : H→G) (s t : Bool) (ls : List (Letter (H→G))) (w : D) :
    connector u row v (pull φ c) (pull φ c') s t (ls.map (letter (pull φ))) w=
      connector (u w) (row w) (v w) (c (φ w)) (c' (φ w)) s t (lettersAt (φ w) ls) := by
  unfold connector; simp only [Pi.mul_apply,Pi.inv_apply,constants_at]; cases s <;> cases t <;> rfl

omit [Fintype H] in
theorem central_at (φ : D→H) (row u v : D→G) (c : H→G) (s : Bool) (ls : List (Letter (H→G))) (w : D) :
    central row u v (pull φ c) s (ls.map (letter (pull φ))) w=
      central (row w) (u w) (v w) (c (φ w)) s (lettersAt (φ w) ls) := by
  unfold central; simp only [Pi.mul_apply,constants_at]; cases s <;> rfl

abbrev Four (H X Y : Type) := H×(X×Y)×(X×Y)
noncomputable def law (h : Law H) (p : Law X) (q : Law Y) := h.prod ((p.prod q).prod (p.prod q))
def pair (prime : Bool) (t : Four H X Y) := if prime then t.2.2 else t.2.1
def U (a : X→G) (prime : Bool) (t : Four H X Y) := a (pair prime t).1
def V (b : Y→G) (prime : Bool) (t : Four H X Y) := b (pair prime t).2

omit [Group G] in
theorem avg_const (h : Law H) (x : ℝ) : h.avg (fun _ => x)=x := by simp [Law.avg,mean,←Finset.sum_mul,h.total]

omit [Group G] in
theorem one_pair (h : Law H) (p : Law X) (q : Law Y) (η : ℝ) (prime : Bool) (f : WellNestedWordProblem.Exchange.PairLaw.Pair H X Y→G)
    (small : Atom (WellNestedWordProblem.Exchange.PairLaw.law h p q) η f) : Atom (law h p q) η (fun t => f (t.1,pair prime t)) := by
  cases prime
  · apply WellNestedWordProblem.Exchange.PairLaw.fixed_right
    intro _ z
    simpa only [mass,law,WellNestedWordProblem.Exchange.PairLaw.law,WellNestedWordProblem.Exchange.StageBase.prod_chance,pair,Bool.false_eq_true,ite_false] using small z
  · apply WellNestedWordProblem.Exchange.PairLaw.fixed_left
    intro _ z
    simpa only [mass,law,WellNestedWordProblem.Exchange.PairLaw.law,WellNestedWordProblem.Exchange.StageBase.prod_chance,pair,ite_true] using small z

def Couples (e : T→G) (h : Law H) (d n : Nat) (δ : ℝ) (ps : List (Pick (H→G))) :=
  ∀a b L R,ps=L++a::b::R → Gap e h d n δ a b

theorem edges_bound (e : T→G) (h : Law H) (p : Law X) (q : Law Y) (u : X→G) (v : Y→G) (row : G)
    (d n : Nat) (δ η : ℝ) (order : δ≤η) (a : Pick (H→G)) (ps : List (Pick (H→G))) (data : Couples e h d n δ (a::ps))
    (R : Radius e n row) (ub : ∀x,Radius e n (u x)) (vb : ∀y,Radius e n (v y))
    (ou : Oracle e h p u d ((5*d+4)*(n+n)) δ η) (ov : Oracle e h q v d ((5*d+4)*(n+n)) δ η) (prime : Bool) :
    ∀c∈edges (U u prime) (fixed row) (V v prime) (pick (pull (Prod.fst : Four H X Y→H)) a) (ps.map (pick (pull Prod.fst))),
      Atom (law h p q) η c := by
  induction ps generalizing a with
  | nil => simp [edges]
  | cons b bs ih =>
    simp only [List.map_cons,edges]
    intro c mem
    rcases List.mem_append.mp mem with front|tail
    · by_cases same : a.1.2=b.1.2
      · simp [pick,letter,junction,same] at front
      · have opposite : b.1.2= !a.1.2 := (by decide : ∀x y : Bool,x≠y → y= !x) _ _ same
        have eq := WellNestedWordProblem.Exchange.PairLaw.gap e h p q u v row d n δ η order a b opposite (data a b [] bs rfl) R ub vb ou ov
        have which := one_pair h p q η prime _ eq
        have match₀ := (by simpa [junction,pick,letter,same] using front : c=connector (U u prime) (fixed row) (V v prime)
          (pull Prod.fst a.1.1) (pull Prod.fst b.1.1) a.1.2 b.1.2 (a.2.map (letter (pull Prod.fst))))
        rw [match₀]
        convert which using 1
        funext w
        exact connector_at Prod.fst _ _ _ _ _ _ _ _ w
    · exact ih b (fun i j L R eq => data i j (a::L) R (congrArg (a::·) eq)) c tail

theorem all_sources (e : T→G) (h : Law H) (p : Law X) (q : Law Y) (u : X→G) (v : Y→G) (row : G)
    (d n : Nat) (hd : 2≤d) (δ η : ℝ) (order : δ≤η) (pre : List (Letter (H→G))) (a : Pick (H→G)) (ps : List (Pick (H→G)))
    (ini : Initial e h d n δ pre a) (data : Couples e h d n δ (a::ps))
    (R : Radius e n row) (ub : ∀x,Radius e n (u x)) (vb : ∀y,Radius e n (v y))
    (ou : Oracle e h p u d ((5*d+4)*(n+n)) δ η) (ov : Oracle e h q v d ((5*d+4)*(n+n)) δ η) :
    let lift := pull (Prod.fst : Four H X Y→H)
    ∀c∈sources (fixed row) (U u false) (V v false) (U u true) (V v true) (pre.map (letter lift)) (pick lift a) (ps.map (pick lift)),
      Atom (law h p q) η c := by
  classical
  intro lift c mem
  rw [sources] at mem
  rcases List.mem_append.mp mem with l|rr
  · rcases List.mem_append.mp l with inv|ctr
    · obtain ⟨z,inverse,rfl⟩ := List.mem_map.mp inv
      have bound := edges_bound e h p q u v row d n δ η order a ps data R ub vb ou ov true z (List.mem_reverse.mp inverse)
      intro t
      exact (chance_mono _ (fun _ ht => inv_eq_iff_eq_inv.mp ht)).trans (bound t⁻¹)
    · obtain rfl := List.mem_singleton.mp ctr
      apply WellNestedWordProblem.Exchange.PairLaw.fixed_right
      intro other z
      let g (i : H) := central row (u other.1) (v other.2) (a.1.1 i) a.1.2 (lettersAt i pre)
      have bound := WellNestedWordProblem.Exchange.PairLaw.central e h p q u v row g d n hd δ η pre a ini R vb ou ov z
      change chance (h.prod (p.prod q)) _≤η at bound
      rw [WellNestedWordProblem.Exchange.StageBase.prod_chance] at bound
      convert bound using 1
      congr 1; funext i; congr 1; funext xy
      simp only [Pi.mul_apply,Pi.inv_apply,pick,letter,lift,central_at]
      rfl
  · exact edges_bound e h p q u v row d n δ η order a ps data R ub vb ou ov false c rr

#print axioms all_sources
end WellNestedWordProblem.Exchange.FourSwitches
