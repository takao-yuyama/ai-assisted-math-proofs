import WNExchangeFrozenSources

/-! One step of the signed-degree induction. The smaller chain, its
coefficient radii, and its switch atoms all refer to the same independent
outside law. The two auxiliary uses of the lower-degree estimate are
explicit and the original variable is an ordered product of independent
blocks. -/
namespace WellNestedWordProblem.Exchange.DegreeStep
open WellNestedWordProblem.Exchange.RenderedFamily WellNestedWordProblem.Exchange.DonorModel WellNestedWordProblem.Exchange.RenderedSize WellNestedWordProblem.Exchange.Box WellNestedWordProblem.Exchange.Atoms WellNestedWordProblem.Exchange.Radius
open WellNestedWordProblem.Exchange.Commuting WellNestedWordProblem.Exchange.FieldModel WellNestedWordProblem.Exchange.ColumnProduct WellNestedWordProblem.Exchange.GrammarStep WellNestedWordProblem.Exchange.PaddedModel
open WellNestedWordProblem.Exchange.RoleLaw WellNestedWordProblem.Exchange.StageReduction WellNestedWordProblem.Exchange.Chain WellNestedWordProblem.Exchange.RandomEquation WellNestedWordProblem.Exchange.Mixed
open WellNestedWordProblem.Exchange.ChainRadius WellNestedWordProblem.Exchange.SliceProbability WellNestedWordProblem.Exchange.MiddleCoefficients
variable {T G : Type} [Group G]

def auxRadius {d : Nat} {sg : Fin d→Bool} (g : Grid d sg) (r : Nat) :=
  (5*d+4)*(((g.m+1)*(WellNestedWordProblem.Exchange.DonorModel.scale g*r))+((g.m+1)*(WellNestedWordProblem.Exchange.DonorModel.scale g*r)))

def Reduction (e:T→G) {d:Nat} (sg:Fin d→Bool) (g:Grid d sg) (k D m pwr:Nat) : Prop :=
  ∀ (H X : Type) [Fintype H] [Fintype X] (r : Nat) (f : R g→X→G)
      (first : H→G) (cf : H→Fin d→G) (goal : H→G) (h : Law H) (p : R g→Law X),
      (∀j x,Radius e r (f j x)) → (∀z,Radius e r (first z)) → (∀z j,Radius e r (cf z j)) →
      let prob := h.avg (fun z => chance (WellNestedWordProblem.Exchange.IndependentField.pi p) (test f first cf goal z))
      0<prob → ∃ (bs : R g→X) (Z : R g→X→G) (c : Col g) (j : Node g),
      (∀i,∃pre : List (R g),pre.Sublist (list g) ∧ ∀x,Z i x=conjugate
        (1*(pre.map (fun t => f t (bs t))).prod) (f i x*(f i (bs i))⁻¹)) ∧
      let n := WellNestedWordProblem.Exchange.DonorModel.scale g*r
      let outside := law (frozenLaw h (columns p) (WellNestedWordProblem.Exchange.RoleLaw.nodes p) c j) (columns p c) (WellNestedWordProblem.Exchange.RoleLaw.nodes p j)
      ∃ (C : Chain (W g H X (X×X) c j→G)) (tar : W g H X (X×X) c j→G),
        0<arity C ∧ arity C≤d ∧ All e (WellNestedWordProblem.Exchange.FieldRadius.scale g*n) C ∧
        prob^m ≤ (factor k D (lengthAt g (required g n)) : ℝ)^pwr *
          outside.avg (fun a => chance (columns p c) (fun x => run (Z (.inr (.inl c)) x) (point a C)=tar a)) ∧
        ∀δ η : ℝ, δ≤η →
          (∀z∈WellNestedWordProblem.Exchange.OriginalSwitches.original (WellNestedWordProblem.Exchange.AtNormalForm.originalSlots first cf sg),Atom h δ z.2) →
          Oracle e h (p (.inl j)) (Z (.inl j)) d (auxRadius g r) δ η →
          Oracle e h (p (.inr (.inr j))) (Z (.inr (.inr j))) d (auxRadius g r) δ η →
          ∀t∈switches C,Atom outside η t

/-- The exponent on the successful input event may depend on the
grammar and signed shape. It is uniform in lengths and sample spaces. -/
def LawOfReduction (e:T→G) (d:Nat) (sg:Fin d→Bool) : Prop :=
  ∃(g:Grid d sg) (k D m pwr:Nat),0<m ∧ Reduction e sg g k D m pwr

theorem lower_of_grid [Finite T] [Nonempty T] (e : T→G) (mark : T) (one : e mark=1)
    (gridLaw : WellNestedWordProblem.Exchange.Cells.GridLaw {w | WellNestedWordProblem.Exchange.Word.value e w=1}) (d : Nat) (hd : 2≤d) (sg : Fin d→Bool) :
    ∃ (g : Grid d sg) (k D : Nat), Reduction e sg g k D (2^(list g).length*4) 4 := by
  obtain ⟨g,k,D,step⟩ := WellNestedWordProblem.Exchange.SignedStep.lower_of_grid e mark one gridLaw d hd sg
  refine ⟨g,k,D,?_⟩
  intro H X _ _ r f first cf goal h p fr hr cr prob pos
  obtain ⟨bs,Z,c,j,s,J,translated,pre,a,as,C,tar,shape,_,nz,drop,prob_le,canonical,sw⟩ :=
    step H X r f first cf goal h p fr hr cr pos
  let n := WellNestedWordProblem.Exchange.DonorModel.scale g*r
  let V := values f Z bs first cf
  let M := model V e mark n
  have bd := WellNestedWordProblem.Exchange.DonorModel.bounded e r f Z bs first cf fr hr cr (fun j _ => translated j)
  have rad := WellNestedWordProblem.Exchange.FieldRadius.reduced V mark bd c j s J pre a as shape
  refine ⟨bs,Z,c,j,translated,C,tar,nz,by omega,canonical ▸ rad,prob_le,?_⟩
  intro δ η ord old ou ov t hm
  obtain ⟨z,mem,e₁|e₂⟩ := sw t hm
  · simpa only [e₁] using (WellNestedWordProblem.Exchange.FrozenSources.bound mark hd ((g.m+1)*n) n f Z bs first cf h p c j s J pre a as shape
      δ η ord old bd le_rfl ou ov z mem).1
  · simpa only [e₂] using (WellNestedWordProblem.Exchange.FrozenSources.bound mark hd ((g.m+1)*n) n f Z bs first cf h p c j s J pre a as shape
      δ η ord old bd le_rfl ou ov z mem).2

theorem lower [Finite T] [Nonempty T] (e : T→G) (mark : T) (one : e mark=1)
    (wp : WellNestedMCFG.IsWellNestedMCFL {w | WellNestedWordProblem.Exchange.Word.value e w=1}) (d : Nat) (hd : 2≤d) (sg : Fin d→Bool) :
    ∃ (g : Grid d sg) (k D : Nat), Reduction e sg g k D (2^(list g).length*4) 4 :=
  lower_of_grid e mark one (WellNestedWordProblem.Exchange.Cells.grid_law wp) d hd sg

theorem law_of_grammar [Finite T] [Nonempty T] (e:T→G) (mark:T) (one:e mark=1)
    (wp:WellNestedMCFG.IsWellNestedMCFL {w | WellNestedWordProblem.Exchange.Word.value e w=1}) (d:Nat) (hd:2≤d) (sg:Fin d→Bool) :
    LawOfReduction e d sg := by
  obtain ⟨g,k,D,step⟩ := lower e mark one wp d hd sg
  exact ⟨g,k,D,_,4,by positivity,step⟩

#print axioms lower
end WellNestedWordProblem.Exchange.DegreeStep
