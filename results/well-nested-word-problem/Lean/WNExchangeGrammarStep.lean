import WNExchangeColumnProduct
import WNExchangeStageReduction

/-! Direct lower-degree probability step from a genuine grammar record.
The original coefficient sample and every frozen coordinate retain their
joint law. The new selected donor is independent of this law. -/
namespace WellNestedWordProblem.Exchange.GrammarStep
open WellNestedWordProblem.Exchange.RenderedFamily WellNestedWordProblem.Exchange.FieldModel WellNestedWordProblem.Exchange.FieldRectangle WellNestedWordProblem.Exchange.ColumnProduct
open WellNestedWordProblem.Exchange.Box WellNestedWordProblem.Exchange.Atoms WellNestedWordProblem.Exchange.Mixed WellNestedWordProblem.Exchange.Chain WellNestedWordProblem.Exchange.Runs WellNestedWordProblem.Exchange.NormalizedReduction
open WellNestedWordProblem.Exchange.RandomEquation WellNestedWordProblem.Exchange.StageReduction WellNestedWordProblem.Exchange.GrammarCorners WellNestedWordProblem.Exchange.NodeFields WellNestedWordProblem.Exchange.Address
variable {d B : Nat} {sg : Fin d→Bool} {g : Grid d sg} {G T H X Y : Type} [Group G]
variable {M : Model g G T H X Y} {e : T→G} {mark : T} [Fintype H] [Fintype X] [Fintype Y] [Fintype (Index M e)] {wt : Index M e→ℝ}

abbrev Frozen (g : Grid d sg) (H X Y : Type) (k : Col g) (j : Node g) :=
  H×({c : Col g // c≠k}→X)×({p : Node g // p≠j}→Y)

abbrev W (g : Grid d sg) (H X Y : Type) (k : Col g) (j : Node g) := Outside (Frozen g H X Y k j) X Y

noncomputable def frozenLaw (h : Law H) (p : Col g→Law X) (q : Node g→Law Y) (k : Col g) (j : Node g) :
    Law (Frozen g H X Y k j) := h.prod ((WellNestedWordProblem.Exchange.IndependentField.pi (fun i : {c : Col g // c≠k} => p i)).prod
      (WellNestedWordProblem.Exchange.IndependentField.pi (fun i : {c : Node g // c≠j} => q i)))

def lmul (M : Model g G T H X Y) {k : Col g} {j : Node g} (s : Slice k) (w : W g H X Y k j) :=
  (s.before.map (frozen k M.change w.1.2.1)).prod
def rmul (M : Model g G T H X Y) {k : Col g} {j : Node g} (s : Slice k) (w : W g H X Y k j) :=
  (s.after_.map (frozen k M.change w.1.2.1)).prod
def base (M : Model g G T H X Y) (k : Col g) {j : Node g} (w : W g H X Y k j) :=
  product (row M (put k w.1.2.1 w.2.1))
def u (M : Model g G T H X Y) {k : Col g} (j : Node g) (w : W g H X Y k j) := (M.aux j w.2.2.1).1
def v (M : Model g G T H X Y) {k : Col g} (j : Node g) (w : W g H X Y k j) := (M.aux j w.2.2.1).2
def u' (M : Model g G T H X Y) {k : Col g} (j : Node g) (w : W g H X Y k j) := (M.aux j w.2.2.2).1
def v' (M : Model g G T H X Y) {k : Col g} (j : Node g) (w : W g H X Y k j) := (M.aux j w.2.2.2).2
def jobs (M : Model g G T H X Y) (k : Col g) (j : Node g) (J : Finset (Fin d)) :=
  WellNestedWordProblem.Exchange.CornerNode.jobs (fun i (w : W g H X Y k j) => M.coeff w.1.1 i) sg J

theorem lower_exact (R : Record g e mark (sp M e) (cs M e) (ex M e) wt B) {n : Nat} (spell : Spelling M e n)
    (one : e mark=1) (h : Law H) (p : Col g→Law X) (q : Node g→Law Y)
    (j : Node g) (atP : At j.val (.node R.kids) g.tree) (s : Slice R.column) :
    let W' := W g H X Y R.column j
    let source := jobs M R.column j R.minor
    let law' := law (frozenLaw h p q R.column j) (p R.column) (q j)
    ∃ (pre : List (Letter (W'→G))) (z : Pick (W'→G)) (zs : List (Pick (W'→G))) (C : Chain (W'→G)) (target : W'→G),
      flatten ⟨pre,z::zs⟩=source ∧ arity C=2*R.minor.card ∧ arity C<d+1 ∧
      (h.avg (fun hc => (WellNestedWordProblem.Exchange.IndependentField.pi p).avg (fun ac => chance (WellNestedWordProblem.Exchange.IndependentField.pi q) (Event R hc ac))))^4 ≤
        law'.avg (fun w => chance (p R.column) (fun x => run (M.change R.column x) (point w C)=target w)) ∧
      C=computed (lmul M s) (rmul M s) (base M R.column) (u M j) (v M j) (u' M j) (v' M j) pre z zs ∧
      ∀c∈switches C,∃t∈sources (base M R.column) (u M j) (v M j) (u' M j) (v' M j) pre z zs,
        c=conjugate (rmul M s) t ∨ c=conjugate (lmul M s)⁻¹ t := by
  classical
  intro W' source law'
  let E (t : Frozen g H X Y R.column j) (x : X) (y : Y) := Event R t.1 (put R.column t.2.1 x) (put j t.2.2 y)
  have sz : source.countP (fun a => a.2.2)=R.minor.card := WellNestedWordProblem.Exchange.CornerNode.jobs_count _ _ _
  have identified (w : W') : jobsAt w source=WellNestedWordProblem.Exchange.CornerNode.jobs (M.coeff w.1.1) sg R.minor := by
    simp [jobsAt,source,jobs,WellNestedWordProblem.Exchange.CornerNode.jobs,List.map_map,Function.comp_def]
  have four (t : Frozen g H X Y R.column j) (x x' : X) (y y' : Y) :
      let w : W' := (t,x,y,y')
      E t x y → E t x' y → E t x y' → E t x' y' →
      F (base M R.column w) (u M j w) (v M j w) (lmul M s w*M.change R.column x'*rmul M s w) (jobsAt w source) =
      F (base M R.column w) (u' M j w) (v' M j w) (lmul M s w*M.change R.column x'*rmul M s w) (jobsAt w source) := by
    intro w h₁ h₂ h₃ h₄
    rw [identified]
    have fs := formula R.column s M.change t.2.1 x'
    change product (row M (put R.column t.2.1 x'))=lmul M s w*M.change R.column x'*rmul M s w at fs
    rw [←fs]
    exact rectangular R spell one j atP t.1 t.2.1 t.2.2 x x' y y' h₁ h₂ h₃ h₄
  obtain ⟨pre,z,zs,C,target,shape,n,lt,bound,canonical,sw⟩ := WellNestedWordProblem.Exchange.StageReduction.reduce_exact (frozenLaw h p q R.column j)
      (p R.column) (q j) E (M.change R.column) (lmul M s) (rmul M s) (base M R.column) (u M j) (v M j) (u' M j) (v' M j)
      source (d+1) (sz ▸ R.positive) (sz ▸ R.drop) four
  refine ⟨pre,z,zs,C,target,shape,n.trans (congrArg (2*·) sz),lt,?_,canonical,sw⟩
  have same : (h.avg (fun hc => (WellNestedWordProblem.Exchange.IndependentField.pi p).avg (fun ac => chance (WellNestedWordProblem.Exchange.IndependentField.pi q) (Event R hc ac)))) =
      (frozenLaw h p q R.column j).avg (fun t => (p R.column).avg (fun x => chance (q j) (E t x))) := by
    simp only [frozenLaw,avg_prod]
    congr 1; funext hc
    exact WellNestedWordProblem.Exchange.IndependentField.three_fields p q R.column j
      (fun ac br => if Event R hc ac br then 1 else 0)
  rw [same]; exact bound

theorem lower (R : Record g e mark (sp M e) (cs M e) (ex M e) wt B) {n : Nat} (spell : Spelling M e n)
    (one : e mark=1) (h : Law H) (p : Col g→Law X) (q : Node g→Law Y)
    (j : Node g) (atP : At j.val (.node R.kids) g.tree) (s : Slice R.column) :
    let W' := W g H X Y R.column j
    let source := jobs M R.column j R.minor
    let law' := law (frozenLaw h p q R.column j) (p R.column) (q j)
    ∃ (pre : List (Letter (W'→G))) (z : Pick (W'→G)) (zs : List (Pick (W'→G))) (C : Chain (W'→G)) (target : W'→G),
      flatten ⟨pre,z::zs⟩=source ∧ arity C=2*R.minor.card ∧ arity C<d+1 ∧
      (h.avg (fun hc => (WellNestedWordProblem.Exchange.IndependentField.pi p).avg (fun ac => chance (WellNestedWordProblem.Exchange.IndependentField.pi q) (Event R hc ac))))^4 ≤
        law'.avg (fun w => chance (p R.column) (fun x => run (M.change R.column x) (point w C)=target w)) ∧
      ∀c∈switches C,∃t∈sources (base M R.column) (u M j) (v M j) (u' M j) (v' M j) pre z zs,
        c=conjugate (rmul M s) t ∨ c=conjugate (lmul M s)⁻¹ t := by
  obtain ⟨pre,z,zs,C,tar,shape,n,lt,bound,_,sw⟩ := lower_exact R spell one h p q j atP s
  exact ⟨pre,z,zs,C,tar,shape,n,lt,bound,sw⟩

#print axioms lower
end WellNestedWordProblem.Exchange.GrammarStep
