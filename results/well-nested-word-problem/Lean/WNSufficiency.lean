import TALMonoidClassification
import KanazawaSalvati.Grammar
import Mathlib.Basic.Finite.Sum
import Mathlib.Basic.Finite.Prod

/-! A context-free grammar over a finite alphabet, in the finite tree
presentation used by the group formalization, gives a fan-out one grammar in
the Horn-clause presentation used by the Kanazawa–Salvati formalization. -/
namespace WellNestedWordProblem.Sufficiency

open MullerSchupp.FiniteCFGAssembly WellNestedMCFG

private def tag : Rhs T N → Unit ⊕ (T ⊕ (N ⊕ ((N × N) ⊕ (N × N × N))))
  | .empty => .inl ()
  | .letter x => .inr (.inl x)
  | .unit a => .inr (.inr (.inl a))
  | .pair a b => .inr (.inr (.inr (.inl (a,b))))
  | .triple a b c => .inr (.inr (.inr (.inr (a,b,c))))

private instance [Finite T] [Finite N] : Finite (Rhs T N) :=
  Finite.of_injective tag (by intro x y h; cases x <;> cases y <;> simp_all [tag])

/-- Every used child contributes exactly its sole component. -/
def encode (a : N) : Rhs T N → Rule T N
  | .empty => ⟨a, [], [[]]⟩
  | .letter x => ⟨a, [], [[.inl x]]⟩
  | .unit b => ⟨a, [b], [[.inr (0,0)]]⟩
  | .pair b c => ⟨a, [b,c], [[.inr (0,0),.inr (1,0)]]⟩
  | .triple b c d => ⟨a, [b,c,d], [[.inr (0,0),.inr (1,0),.inr (2,0)]]⟩

private theorem ordered_vars (a : N) (r : Rhs T N) :
    vars (encode a r).terms = bodyVariables (fun _ => 1) (encode a r).body := by
  cases r <;> rfl

private theorem well (a : N) (r : Rhs T N) : (encode a r).WellNested (fun _ => 1) := by
  refine ⟨(ordered_vars a r) ▸ List.Perm.refl _, ?_, ?_⟩
  · intro i hi
    cases r <;> simp only [encode, List.length_cons, List.length_nil] at hi <;>
      first | omega | (rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;>
        first | omega | rfl)
  · intro i i' j k j' k' _ h _ sub
    have mem := sub.subset (show (i,k) ∈ [(i,j),(i',j'),(i,k),(i',k')] by simp)
    have zero (v : Variable) (hv : v ∈ vars (encode a r).terms) : v.2 = 0 := by
      cases r <;> simp [encode, vars] at hv <;> grind
    have hz := zero _ mem
    omega

def grammar [Finite T] [Finite N] (rs : Rules T N) (s : N) : Grammar T N where
  arity _ := 1
  arity_pos _ := by decide
  start := s
  start_arity := rfl
  rules := (fun p : N × Rhs T N => encode p.1 p.2) '' {p | rs p.1 p.2}
  rules_finite := (Set.toFinite _).image _
  valid := by
    rintro _ ⟨⟨a,r⟩,_,rfl⟩
    exact ⟨by cases r <;> rfl, (well a r).1.subperm⟩

theorem grammar_well [Finite T] [Finite N] (rs : Rules T N) (s : N) :
    (grammar rs s).WellNested := by
  rintro _ ⟨⟨a,r⟩,_,rfl⟩
  exact well a r

private theorem rule_mem [Finite T] [Finite N] {rs : Rules T N} {a : N} {r : Rhs T N}
    (s : N) (h : rs a r) : encode a r ∈ (grammar rs s).rules :=
  ⟨(a,r),h,rfl⟩

theorem of_tree [Finite T] [Finite N] {rs : Rules T N} {a : N} {w : List T}
    (s : N) (d : Tree rs a w) : (grammar rs s).Derives a [w] := by
  induction d with
  | empty h => exact Grammar.Derives.step _ (rule_mem s h) [] .nil
  | letter h => exact Grammar.Derives.step _ (rule_mem s h) [] .nil
  | unit h _ ih =>
    simpa [encode,evalTerms,evalSymbol] using
      (Grammar.Derives.step _ (rule_mem s h) _ (.cons ih .nil))
  | pair h _ _ ih₁ ih₂ =>
    simpa [encode,evalTerms,evalSymbol] using
      (Grammar.Derives.step _ (rule_mem s h) _ (.cons ih₁ (.cons ih₂ .nil)))
  | triple h _ _ _ ih₁ ih₂ ih₃ =>
    simpa [encode,evalTerms,evalSymbol,List.append_assoc] using
      (Grammar.Derives.step _ (rule_mem s h) _ (.cons ih₁ (.cons ih₂ (.cons ih₃ .nil))))

theorem to_tree [Finite T] [Finite N] {rs : Rules T N} {a : N} {xs : Tuple T}
    (s : N) (d : (grammar rs s).Derives a xs) : ∃ w, xs = [w] ∧ Tree rs a w := by
  let P := fun a x => ∃ w, x = [w] ∧ Tree rs a w
  refine Grammar.Derives.rec (motive_1 := fun a xs _ => P a xs)
    (motive_2 := fun as args _ => List.Forall₂ P as args) ?_ .nil ?_ d
  · rintro _ ⟨⟨b,r⟩,h,rfl⟩ args _ ih
    change rs b r at h
    cases r with
    | empty =>
      obtain rfl := List.forall₂_nil_left_iff.mp ih
      exact ⟨[],rfl,.empty h⟩
    | letter t =>
      obtain rfl := List.forall₂_nil_left_iff.mp ih
      exact ⟨[t],rfl,.letter h⟩
    | unit c =>
      obtain ⟨_,tail,⟨u,rfl,hu⟩,rest,rfl⟩ := List.forall₂_cons_left_iff.mp ih
      obtain rfl := List.forall₂_nil_left_iff.mp rest
      exact ⟨u, by simp [encode,evalTerms,evalSymbol], .unit h hu⟩
    | pair c e =>
      obtain ⟨_,tail₁,⟨u,rfl,hu⟩,rst₁,rfl⟩ := List.forall₂_cons_left_iff.mp ih
      obtain ⟨_,tail₂,⟨v,rfl,hv⟩,rst₂,rfl⟩ := List.forall₂_cons_left_iff.mp rst₁
      obtain rfl := List.forall₂_nil_left_iff.mp rst₂
      exact ⟨u++v, by simp [encode,evalTerms,evalSymbol], .pair h hu hv⟩
    | triple c e f =>
      obtain ⟨_,tail₁,⟨u,rfl,hu⟩,rst₁,rfl⟩ := List.forall₂_cons_left_iff.mp ih
      obtain ⟨_,tail₂,⟨v,rfl,hv⟩,rst₂,rfl⟩ := List.forall₂_cons_left_iff.mp rst₁
      obtain ⟨_,tail₃,⟨w,rfl,hw⟩,rst₃,rfl⟩ := List.forall₂_cons_left_iff.mp rst₂
      obtain rfl := List.forall₂_nil_left_iff.mp rst₃
      exact ⟨(u++v)++w, by simp [encode,evalTerms,evalSymbol,List.append_assoc], .triple h hu hv hw⟩
  · intro _ _ _ _ _ _ ih ihs
    exact .cons ih ihs

theorem of_isContextFree [Finite T] {L : Language T} (cf : MullerSchupp.CheckedPathLanguages.IsContextFree L) :
    IsWellNestedMCFL L := by
  obtain ⟨n,rs,s,lang⟩ := cf
  cases n with
  | zero => exact s.elim0
  | succ n =>
    refine ⟨n, grammar rs s, grammar_well rs s, Set.ext (fun w => ?_)⟩
    constructor
    · intro d
      obtain ⟨u,e,hu⟩ := to_tree s d
      cases e
      exact (lang w).mp hu
    · intro hw
      exact of_tree s ((lang w).mpr hw)

/-- Finite-index freeness implies well-nested multiple context-freeness
for the actual word problem over an arbitrary finite monoid generating alphabet. -/
theorem isWellNestedMCFL_of_isVirtuallyFree {G T : Type} [MullerSchupp.GroupComparisons.GroupLaw G] {ev : T → G}
    (m : TreeAdjoiningLanguages.MonoidWordMarking.Marking ev) (free : MullerSchupp.VirtuallyFreeWords.IsVirtuallyFree G) :
    IsWellNestedMCFL {w | MullerSchupp.GrammarDifferences.read ev w = MullerSchupp.GroupComparisons.GroupLaw.one} := by
  let : Finite T := Finite.of_surjective (fun i : Fin m.letters.length => m.letters[i.val])
    (fun t => by
      obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp (m.all t)
      exact ⟨⟨i,hi⟩,e⟩)
  exact of_isContextFree ((TreeAdjoiningLanguages.MonoidClassification.isTAL_iff_isContextFree m).mp
    ((TreeAdjoiningLanguages.MonoidClassification.isTAL_iff_isVirtuallyFree m).mpr free))

#print axioms isWellNestedMCFL_of_isVirtuallyFree

end WellNestedWordProblem.Sufficiency
