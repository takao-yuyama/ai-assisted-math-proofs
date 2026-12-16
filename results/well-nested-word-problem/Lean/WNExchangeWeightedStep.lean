import WNExchangeHeavyField

/-! The weighted signed-equation step. All choices of the cut, address,
minority, fresh coordinate, and lower-degree equation are made by the
genuine word-problem grammar. The only success event is that the uniform
substitutions and exterior equation hold. -/
namespace WellNestedWordProblem.Exchange.WeightedStep
open WellNestedWordProblem.Exchange.RenderedFamily WellNestedWordProblem.Exchange.RenderedSize WellNestedWordProblem.Exchange.FieldModel WellNestedWordProblem.Exchange.FieldRectangle WellNestedWordProblem.Exchange.HeavyField
open WellNestedWordProblem.Exchange.GrammarStep WellNestedWordProblem.Exchange.ColumnProduct WellNestedWordProblem.Exchange.GrammarCorners WellNestedWordProblem.Exchange.Address WellNestedWordProblem.Exchange.NodeFields
open WellNestedWordProblem.Exchange.Box WellNestedWordProblem.Exchange.Atoms WellNestedWordProblem.Exchange.Mixed WellNestedWordProblem.Exchange.Chain WellNestedWordProblem.Exchange.Runs WellNestedWordProblem.Exchange.NormalizedReduction
open WellNestedWordProblem.Exchange.RandomEquation WellNestedWordProblem.Exchange.StageReduction WellNestedWordProblem.Exchange.Commuting
variable {T G : Type} [Group G]

theorem strictly_lower_exact_of_grid [Finite T] [Nonempty T] (e : T→G) (mark : T) (one : e mark=1)
    (gridLaw : WellNestedWordProblem.Exchange.Cells.GridLaw {w | WellNestedWordProblem.Exchange.Word.value e w=1}) (d : Nat) (hd : 2≤d) (sg : Fin d→Bool) :
    ∃ (g : Grid d sg) (k D : Nat), ∀ (H X Y : Type) [Fintype H] [Fintype X] [Fintype Y]
      (M : Model g G T H X Y) [Fintype (Index M e)] (w : Nat), Spelling M e w →
      ∀ (h : Law H) (p : Col g→Law X) (q : Node g→Law Y), 0<chance (allLaw h p q) (Good M e) →
      ∃ (R : Record g e mark (sp M e) (cs M e) (ex M e) (weights M e h p q) (factor k D (lengthAt g w)))
        (j : Node g) (s : Slice R.column), At j.val (.node R.kids) g.tree ∧
        let W' := W g H X Y R.column j
        let src := WellNestedWordProblem.Exchange.GrammarStep.jobs M R.column j R.minor
        let outside := law (frozenLaw h p q R.column j) (p R.column) (q j)
        ∃ (pre : List (Letter (W'→G))) (z : Pick (W'→G)) (zs : List (Pick (W'→G))) (C : Chain (W'→G)) (goal : W'→G),
          flatten ⟨pre,z::zs⟩=src ∧ arity C=2*R.minor.card ∧ 0<arity C ∧ arity C<d+1 ∧
          (chance (allLaw h p q) (Good M e))^4 ≤ (factor k D (lengthAt g w) : ℝ)^4 *
            outside.avg (fun a => chance (p R.column) (fun x => run (M.change R.column x) (point a C)=goal a)) ∧
          C=computed (lmul M s) (rmul M s) (base M R.column) (u M j) (v M j) (u' M j) (v' M j) pre z zs ∧
          ∀c∈switches C, ∃t∈sources (base M R.column) (u M j) (v M j) (u' M j) (v' M j) pre z zs,
            c=conjugate (rmul M s) t ∨ c=conjugate (lmul M s)⁻¹ t := by
  obtain ⟨g,k,D,choose⟩ := WellNestedWordProblem.Exchange.HeavyField.choose_of_grid e mark one gridLaw d hd sg
  refine ⟨g,k,D,?_⟩
  intro H X Y _ _ _ M _ w spell h p q pos
  obtain ⟨R⟩ := choose H X Y M w spell h p q pos
  obtain ⟨path,atP⟩ := address R.path
  let j : Node g := ⟨path,present atP⟩
  obtain ⟨s⟩ := slice R.column
  obtain ⟨pre,z,zs,C,goal,source,degree,drop,bound,canonical,sw⟩ := lower_exact R spell one h p q j atP s
  have heavy := R.mass
  rw [good_mass,event_mass] at heavy
  have major := pow_le_pow_left₀ pos.le heavy 4
  rw [mul_pow] at major
  have non : 0<arity C := by rw [degree]; exact Nat.mul_pos (by decide) R.positive
  refine ⟨R,j,s,atP,pre,z,zs,C,goal,source,degree,non,drop,major.trans ?_,canonical,sw⟩
  apply mul_le_mul_of_nonneg_left bound; positivity

theorem strictly_lower_exact [Finite T] [Nonempty T] (e : T→G) (mark : T) (one : e mark=1)
    (wp : WellNestedMCFG.IsWellNestedMCFL {w | WellNestedWordProblem.Exchange.Word.value e w=1}) (d : Nat) (hd : 2≤d) (sg : Fin d→Bool) :
    ∃ (g : Grid d sg) (k D : Nat), ∀ (H X Y : Type) [Fintype H] [Fintype X] [Fintype Y]
      (M : Model g G T H X Y) [Fintype (Index M e)] (w : Nat), Spelling M e w →
      ∀ (h : Law H) (p : Col g→Law X) (q : Node g→Law Y), 0<chance (allLaw h p q) (Good M e) →
      ∃ (R : Record g e mark (sp M e) (cs M e) (ex M e) (weights M e h p q) (factor k D (lengthAt g w)))
        (j : Node g) (s : Slice R.column), At j.val (.node R.kids) g.tree ∧
        let W' := W g H X Y R.column j
        let src := WellNestedWordProblem.Exchange.GrammarStep.jobs M R.column j R.minor
        let outside := law (frozenLaw h p q R.column j) (p R.column) (q j)
        ∃ (pre : List (Letter (W'→G))) (z : Pick (W'→G)) (zs : List (Pick (W'→G))) (C : Chain (W'→G)) (goal : W'→G),
          flatten ⟨pre,z::zs⟩=src ∧ arity C=2*R.minor.card ∧ 0<arity C ∧ arity C<d+1 ∧
          (chance (allLaw h p q) (Good M e))^4 ≤ (factor k D (lengthAt g w) : ℝ)^4 *
            outside.avg (fun a => chance (p R.column) (fun x => run (M.change R.column x) (point a C)=goal a)) ∧
          C=computed (lmul M s) (rmul M s) (base M R.column) (u M j) (v M j) (u' M j) (v' M j) pre z zs ∧
          ∀c∈switches C, ∃t∈sources (base M R.column) (u M j) (v M j) (u' M j) (v' M j) pre z zs,
            c=conjugate (rmul M s) t ∨ c=conjugate (lmul M s)⁻¹ t :=
  strictly_lower_exact_of_grid e mark one (WellNestedWordProblem.Exchange.Cells.grid_law wp) d hd sg

theorem strictly_lower [Finite T] [Nonempty T] (e : T→G) (mark : T) (one : e mark=1)
    (wp : WellNestedMCFG.IsWellNestedMCFL {w | WellNestedWordProblem.Exchange.Word.value e w=1}) (d : Nat) (hd : 2≤d) (sg : Fin d→Bool) :
    ∃ (g : Grid d sg) (k D : Nat), ∀ (H X Y : Type) [Fintype H] [Fintype X] [Fintype Y]
      (M : Model g G T H X Y) [Fintype (Index M e)] (w : Nat), Spelling M e w →
      ∀ (h : Law H) (p : Col g→Law X) (q : Node g→Law Y), 0<chance (allLaw h p q) (Good M e) →
      ∃ (R : Record g e mark (sp M e) (cs M e) (ex M e) (weights M e h p q) (factor k D (lengthAt g w)))
        (j : Node g) (s : Slice R.column), At j.val (.node R.kids) g.tree ∧
        let W' := W g H X Y R.column j
        let src := WellNestedWordProblem.Exchange.GrammarStep.jobs M R.column j R.minor
        let outside := law (frozenLaw h p q R.column j) (p R.column) (q j)
        ∃ (pre : List (Letter (W'→G))) (z : Pick (W'→G)) (zs : List (Pick (W'→G))) (C : Chain (W'→G)) (goal : W'→G),
          flatten ⟨pre,z::zs⟩=src ∧ arity C=2*R.minor.card ∧ 0<arity C ∧ arity C<d+1 ∧
          (chance (allLaw h p q) (Good M e))^4 ≤ (factor k D (lengthAt g w) : ℝ)^4 *
            outside.avg (fun a => chance (p R.column) (fun x => run (M.change R.column x) (point a C)=goal a)) ∧
          ∀c∈switches C, ∃t∈sources (base M R.column) (u M j) (v M j) (u' M j) (v' M j) pre z zs,
            c=conjugate (rmul M s) t ∨ c=conjugate (lmul M s)⁻¹ t := by
  obtain ⟨g,k,D,choose⟩ := strictly_lower_exact e mark one wp d hd sg
  refine ⟨g,k,D,?_⟩
  intro H X Y _ _ _ M _ w spell h p q pos
  obtain ⟨R,j,s,path,pre,z,zs,C,tar,shape,n,nz,lt,bound,_,sw⟩ := choose H X Y M w spell h p q pos
  exact ⟨R,j,s,path,pre,z,zs,C,tar,shape,n,nz,lt,bound,sw⟩

#print axioms strictly_lower
end WellNestedWordProblem.Exchange.WeightedStep
