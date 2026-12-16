import WNExchangeGrammarStep

/-! Choose the heavy grammar record directly from the full product of
the coefficient and donor laws restricted to successful uniform words. -/
namespace WellNestedWordProblem.Exchange.HeavyField
open WellNestedWordProblem.Exchange.RenderedFamily WellNestedWordProblem.Exchange.RenderedSize WellNestedWordProblem.Exchange.FieldModel WellNestedWordProblem.Exchange.FieldRectangle
open WellNestedWordProblem.Exchange.Box WellNestedWordProblem.Exchange.Atoms WellNestedWordProblem.Exchange.Probability
variable {T G H X Y : Type} [Group G] [Fintype H] [Fintype X] [Fintype Y]
variable {d B : Nat} {sg : Fin d→Bool} {g : Grid d sg}

noncomputable def allLaw (h : Law H) (p : Col g→Law X) (q : Node g→Law Y) : Law (Sample g H X Y) :=
  h.prod ((WellNestedWordProblem.Exchange.IndependentField.pi p).prod (WellNestedWordProblem.Exchange.IndependentField.pi q))

noncomputable def weights (M : Model g G T H X Y) (e : T→G) (h : Law H) (p : Col g→Law X) (q : Node g→Law Y)
    (z : Index M e) := (allLaw h p q).atom z.val

theorem finite_chance {Z : Type} [Fintype Z] (a : Law Z) (s : Finset Z) : chance a (fun z => z∈s)=∑z∈s,a.atom z := by
  classical
  simp [chance,Law.avg,mean,mul_ite]

theorem restricted {Z : Type} [Fintype Z] (a : Law Z) (P : Z→Prop) (E : Finset {z // P z}) :
    ∑ z∈E,a.atom z.val = chance a (fun z => ∃ ez : P z, (⟨z,ez⟩ : {z // P z})∈E) := by
  classical
  let emb : {z // P z} ↪ Z := ⟨Subtype.val,Subtype.val_injective⟩
  have eq : (fun z => ∃ ez : P z, (⟨z,ez⟩ : {z // P z})∈E)=(fun z => z∈E.map emb) := by
    funext z; apply propext
    constructor
    · rintro ⟨ez,ok⟩; exact Finset.mem_map.mpr ⟨⟨z,ez⟩,ok,rfl⟩
    · intro h; obtain ⟨⟨v,ev⟩,ok,rfl⟩ := Finset.mem_map.mp h; exact ⟨ev,ok⟩
  rw [eq,finite_chance,Finset.sum_map]; rfl

theorem good_mass (M : Model g G T H X Y) (e : T→G) [Fintype (Index M e)]
    (h : Law H) (p : Col g→Law X) (q : Node g→Law Y) :
    ∑z,weights M e h p q z=chance (allLaw h p q) (Good M e) := by
  simpa [weights] using restricted (allLaw h p q) (Good M e) Finset.univ

theorem event_mass (M : Model g G T H X Y) (e : T→G) [Fintype (Index M e)] (mark : T)
    (h : Law H) (p : Col g→Law X) (q : Node g→Law Y)
    (R : Record g e mark (sp M e) (cs M e) (ex M e) (weights M e h p q) B) :
    (∑z∈R.event,weights M e h p q z)=h.avg (fun hc => (WellNestedWordProblem.Exchange.IndependentField.pi p).avg
      (fun ac => chance (WellNestedWordProblem.Exchange.IndependentField.pi q) (Event R hc ac))) := by
  have eq := restricted (allLaw h p q) (Good M e) R.event
  refine eq.trans ?_
  simp only [allLaw,chance,avg_prod]
  congr 1

theorem choose_of_grid [Finite T] [Nonempty T] (e : T→G) (mark : T) (one : e mark=1)
    (gridLaw : WellNestedWordProblem.Exchange.Cells.GridLaw {w | WellNestedWordProblem.Exchange.Word.value e w=1}) (d : Nat) (hd : 2≤d) (sg : Fin d→Bool) :
    ∃ (g : Grid d sg) (k D : Nat),∀ (H X Y : Type) [Fintype H] [Fintype X] [Fintype Y]
      (M : Model g G T H X Y) [Fintype (Index M e)] (w : Nat), Spelling M e w →
      ∀ (h : Law H) (p : Col g→Law X) (q : Node g→Law Y),
      0<chance (allLaw h p q) (Good M e) →
      Nonempty (Record g e mark (sp M e) (cs M e) (ex M e) (weights M e h p q)
        (WellNestedWordProblem.Exchange.Commuting.factor k D (lengthAt g w))) := by
  obtain ⟨g,k,D,main⟩ := build_of_grid e gridLaw d hd sg
  refine ⟨g,k,D,?_⟩
  intro H X Y _ _ _ M _ w spell h p q pos
  apply main (n:=lengthAt g w) (Index M e) mark (sp M e) (cs M e) (ex M e) (weights M e h p q)
      (fun z => (allLaw h p q).nonneg z.val) (by rwa [good_mass])
  · intro x y j
    have size (z : Index M e) := WellNestedWordProblem.Exchange.RenderedSize.width g w (sp M e z) (cs M e z) (ex M e z)
      (spell.length_aux _ _) (fun _ b c => spell.length_cell c _ b) (spell.length_tail _ _) j
    exact (size x).trans (size y).symm
  · intro z
    exact marked_size g w mark _ _ _ (spell.length_aux _ _) (fun _ b c => spell.length_cell c _ b) (spell.length_tail _ _)
  · exact WellNestedWordProblem.Exchange.FieldModel.accepted M e mark one spell

theorem choose [Finite T] [Nonempty T] (e : T→G) (mark : T) (one : e mark=1)
    (wn : WellNestedMCFG.IsWellNestedMCFL {w | WellNestedWordProblem.Exchange.Word.value e w=1}) (d : Nat) (hd : 2≤d) (sg : Fin d→Bool) :
    ∃ (g : Grid d sg) (k D : Nat),∀ (H X Y : Type) [Fintype H] [Fintype X] [Fintype Y]
      (M : Model g G T H X Y) [Fintype (Index M e)] (w : Nat), Spelling M e w →
      ∀ (h : Law H) (p : Col g→Law X) (q : Node g→Law Y),
      0<chance (allLaw h p q) (Good M e) →
      Nonempty (Record g e mark (sp M e) (cs M e) (ex M e) (weights M e h p q)
        (WellNestedWordProblem.Exchange.Commuting.factor k D (lengthAt g w))) :=
  choose_of_grid e mark one (WellNestedWordProblem.Exchange.Cells.grid_law wn) d hd sg

#print axioms choose
#print axioms event_mass
end WellNestedWordProblem.Exchange.HeavyField
