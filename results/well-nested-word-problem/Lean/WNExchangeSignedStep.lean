import WNExchangeAllCornersMass

/-! From the original signed group equation to a genuinely smaller signed
equation on one independent block. All substitutions, cuts, and the fixed
baseline are supplied by the grammar and the original product law. -/
namespace WellNestedWordProblem.Exchange.SignedStep
open WellNestedWordProblem.Exchange.DonorModel WellNestedWordProblem.Exchange.FieldBaseline WellNestedWordProblem.Exchange.RoleLaw WellNestedWordProblem.Exchange.FieldModel WellNestedWordProblem.Exchange.PaddedModel
open WellNestedWordProblem.Exchange.RenderedFamily WellNestedWordProblem.Exchange.Box WellNestedWordProblem.Exchange.Atoms WellNestedWordProblem.Exchange.Radius WellNestedWordProblem.Exchange.HeavyField WellNestedWordProblem.Exchange.Mixed
open WellNestedWordProblem.Exchange.GrammarStep WellNestedWordProblem.Exchange.Chain WellNestedWordProblem.Exchange.StageReduction WellNestedWordProblem.Exchange.RandomEquation WellNestedWordProblem.Exchange.NormalizedReduction
open WellNestedWordProblem.Exchange.RenderedSize WellNestedWordProblem.Exchange.Runs WellNestedWordProblem.Exchange.ColumnProduct WellNestedWordProblem.Exchange.Commuting
variable {G T : Type} [Group G]

theorem lower_of_grid [Finite T] [Nonempty T] (e : T→G) (mark : T) (one : e mark=1)
    (gridLaw : WellNestedWordProblem.Exchange.Cells.GridLaw {w | WellNestedWordProblem.Exchange.Word.value e w=1}) (d : Nat) (hd : 2≤d) (sg : Fin d→Bool) :
    ∃ (g : Grid d sg) (k D : Nat), ∀ (H X : Type) [Fintype H] [Fintype X] (r : Nat) (f : R g→X→G)
      (first : H→G) (cf : H→Fin d→G) (goal : H→G) (h : Law H) (p : R g→Law X),
      (∀j x,Radius e r (f j x)) → (∀z,Radius e r (first z)) → (∀z j,Radius e r (cf z j)) →
      let prob := h.avg (fun z => chance (WellNestedWordProblem.Exchange.IndependentField.pi p) (test f first cf goal z))
      0<prob → ∃ (bs : R g→X) (Z : R g→X→G) (c : Col g) (j : Node g) (s : Slice c) (J : Finset (Fin d)),
      (∀i,∃pre : List (R g),pre.Sublist (list g) ∧ ∀x,Z i x=conjugate
        (1*(pre.map (fun t => f t (bs t))).prod) (f i x*(f i (bs i))⁻¹)) ∧
      let V := values f Z bs first cf
      let n := scale g*r
      let M := model V e mark n
      let W' := W g H X (X×X) c j
      let outside := law (frozenLaw h (columns p) (WellNestedWordProblem.Exchange.RoleLaw.nodes p) c j) (columns p c) (WellNestedWordProblem.Exchange.RoleLaw.nodes p j)
      ∃ (pre : List (Letter (W'→G))) (z : Pick (W'→G)) (zs : List (Pick (W'→G))) (C : Chain (W'→G)) (tar : W'→G),
        flatten ⟨pre,z::zs⟩=WellNestedWordProblem.Exchange.GrammarStep.jobs M c j J ∧ arity C=2*J.card ∧ 0<arity C ∧ arity C<d+1 ∧
        prob^(2^(list g).length*4) ≤ (factor k D (lengthAt g (required g n)) : ℝ)^4 *
          outside.avg (fun a => chance (columns p c) (fun x => run (Z (.inr (.inl c)) x) (point a C)=tar a)) ∧
        C=computed (lmul M s) (rmul M s) (base M c) (u M j) (v M j) (u' M j) (v' M j) pre z zs ∧
        ∀v₀∈switches C, ∃t∈sources (base M c) (u M j) (v M j) (u' M j) (v' M j) pre z zs,
          v₀=conjugate (rmul M s) t ∨ v₀=conjugate (lmul M s)⁻¹ t := by
  classical
  obtain ⟨g,k,D,step⟩ := WellNestedWordProblem.Exchange.WeightedStep.strictly_lower_exact_of_grid e mark one gridLaw d hd sg
  refine ⟨g,k,D,?_⟩
  intro H X _ _ r f first cf goal h p fr hr cr prob pos
  obtain ⟨bs,Z,translation,bd,bound⟩ := WellNestedWordProblem.Exchange.AllCornersMass.normalize e mark one r f first cf goal h p fr hr cr
  let V := values f Z bs first cf
  let n := scale g*r
  let M := model V e mark n
  have spell := valid V e mark one n bd
  have good : 0<chance (allLaw h (columns p) (WellNestedWordProblem.Exchange.RoleLaw.nodes p)) (Good M e) :=
    (pow_pos pos _).trans_le bound
  obtain ⟨R,j,s,_,pre,z,zs,C,tar,src,deg,nz,lt,small,canonical,sw⟩ :=
    step H X (X×X) M (required g n) spell h (columns p) (WellNestedWordProblem.Exchange.RoleLaw.nodes p) good
  refine ⟨bs,Z,R.column,j,s,R.minor,fun i => translation i (covers i),pre,z,zs,C,tar,src,deg,nz,lt,?_,canonical,sw⟩
  rw [pow_mul]
  exact (pow_le_pow_left₀ (pow_pos pos _).le bound 4).trans small

theorem lower [Finite T] [Nonempty T] (e : T→G) (mark : T) (one : e mark=1)
    (wp : WellNestedMCFG.IsWellNestedMCFL {w | WellNestedWordProblem.Exchange.Word.value e w=1}) (d : Nat) (hd : 2≤d) (sg : Fin d→Bool) :
    ∃ (g : Grid d sg) (k D : Nat), ∀ (H X : Type) [Fintype H] [Fintype X] (r : Nat) (f : R g→X→G)
      (first : H→G) (cf : H→Fin d→G) (goal : H→G) (h : Law H) (p : R g→Law X),
      (∀j x,Radius e r (f j x)) → (∀z,Radius e r (first z)) → (∀z j,Radius e r (cf z j)) →
      let prob := h.avg (fun z => chance (WellNestedWordProblem.Exchange.IndependentField.pi p) (test f first cf goal z))
      0<prob → ∃ (bs : R g→X) (Z : R g→X→G) (c : Col g) (j : Node g) (s : Slice c) (J : Finset (Fin d)),
      (∀i,∃pre : List (R g),pre.Sublist (list g) ∧ ∀x,Z i x=conjugate
        (1*(pre.map (fun t => f t (bs t))).prod) (f i x*(f i (bs i))⁻¹)) ∧
      let V := values f Z bs first cf
      let n := scale g*r
      let M := model V e mark n
      let W' := W g H X (X×X) c j
      let outside := law (frozenLaw h (columns p) (WellNestedWordProblem.Exchange.RoleLaw.nodes p) c j) (columns p c) (WellNestedWordProblem.Exchange.RoleLaw.nodes p j)
      ∃ (pre : List (Letter (W'→G))) (z : Pick (W'→G)) (zs : List (Pick (W'→G))) (C : Chain (W'→G)) (tar : W'→G),
        flatten ⟨pre,z::zs⟩=WellNestedWordProblem.Exchange.GrammarStep.jobs M c j J ∧ arity C=2*J.card ∧ 0<arity C ∧ arity C<d+1 ∧
        prob^(2^(list g).length*4) ≤ (factor k D (lengthAt g (required g n)) : ℝ)^4 *
          outside.avg (fun a => chance (columns p c) (fun x => run (Z (.inr (.inl c)) x) (point a C)=tar a)) ∧
        C=computed (lmul M s) (rmul M s) (base M c) (u M j) (v M j) (u' M j) (v' M j) pre z zs ∧
        ∀v₀∈switches C, ∃t∈sources (base M c) (u M j) (v M j) (u' M j) (v' M j) pre z zs,
          v₀=conjugate (rmul M s) t ∨ v₀=conjugate (lmul M s)⁻¹ t :=
  lower_of_grid e mark one (WellNestedWordProblem.Exchange.Cells.grid_law wp) d hd sg

#print axioms lower
end WellNestedWordProblem.Exchange.SignedStep
