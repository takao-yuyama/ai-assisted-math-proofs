import WNPlaneInverse
import KanazawaSalvati.FiniteRank
import MonoidWordMarking

/-! A finitely generated group having a well-nested MCFL word problem
cannot contain an embedded copy of the rank-two free abelian group.
The input marking need only generate the group as a monoid. -/
namespace WNPlane
open WellNestedMCFG
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.GrammarDifferences (read)
open TreeAdjoiningLanguages.MonoidWordMarking (Marking)

variable {G H T U : Type} [GroupLaw G] [GroupLaw H]

/-- The additive lattice embedded as a group in the ambient group. -/
structure PlaneEmbedding (G : Type) [GroupLaw G] where
  toFun : ℤ × ℤ → G
  injective : Function.Injective toFun
  zero : toFun 0 = GroupLaw.one
  add : ∀ x y, toFun (x+y) = GroupLaw.mul (toFun x) (toFun y)

theorem subst_read {ev : T→G} {val : U→G} {spell : U→List T}
    (exact_ : ∀u,read ev (spell u)=val u) (w : List U) :
    read ev (w.flatMap spell)=read val w := by
  induction w with
  | nil => rfl
  | cons u w ih => simp only [List.flatMap_cons,MullerSchupp.GrammarDifferences.read_append,MullerSchupp.GrammarDifferences.read,exact_,ih]

theorem pull_word_problem {ev : T→G} (m : Marking ev) (u : List U) (hu : ∀a,a∈u)
    {val : U → G} (nonempty_rep : ∀a, ∃w, w≠[] ∧ read ev w=val a)
    (orig : IsWellNestedMCFL {w | read ev w=GroupLaw.one}) :
    IsWellNestedMCFL {w | read val w=GroupLaw.one} := by
  classical
  choose spell ne exact_ using nonempty_rep
  have h := inverse_nonempty orig m.letters u m.all hu spell ne
  convert h using 1
  ext w
  change read val w=GroupLaw.one ↔ read ev (w.flatMap spell)=GroupLaw.one
  rw [subst_read exact_]

theorem rep_nonempty_of_letter {ev : T→G} (m : Marking ev) (t : T) (g : G) :
    ∃ w, w≠[] ∧ read ev w=g := by
  obtain ⟨w,hw⟩ := m.generates (GroupLaw.mul (GroupLaw.inv (ev t)) g)
  refine ⟨t::w,List.cons_ne_nil _ _,?_⟩
  change GroupLaw.mul (ev t) (read ev w)=g
  rw [hw,←GroupLaw.assoc,GroupLaw.mul_inv,GroupLaw.one_mul]

theorem subgroup_word_problem_of_letter {ev : T→G} (m : Marking ev) (t : T)
    {val : U → H} (u : List U) (hu : ∀a,a∈u)
    (i : H → G) (inj : Function.Injective i) (one : i GroupLaw.one = GroupLaw.one)
    (mul : ∀a b, i (GroupLaw.mul a b) = GroupLaw.mul (i a) (i b))
    (orig : IsWellNestedMCFL {w | read ev w=GroupLaw.one}) :
    IsWellNestedMCFL {w | read val w=GroupLaw.one} := by
  let value := i ∘ val
  have h := pull_word_problem (val := value) m u hu (fun a => rep_nonempty_of_letter m t _) orig
  have he (w : List U) : read value w = i (read val w) := by
    induction w with
    | nil => exact one.symm
    | cons a w ih => change GroupLaw.mul _ (read value w)=_; rw [ih]; exact (mul _ _).symm
  convert h using 1
  ext w
  change read val w=GroupLaw.one ↔ read value w=GroupLaw.one
  rw [he,←one,inj.eq_iff]

theorem mix_weight_ne_zero (a : WellNestedWordProblem.MCFG.Letter) : WellNestedWordProblem.MCFG.mixWeight a ≠ 0 := by
  fin_cases a <;> decide

theorem plane_word (E : PlaneEmbedding G) (w : Word WellNestedWordProblem.MCFG.Letter) :
    read (E.toFun ∘ WellNestedWordProblem.MCFG.mixWeight) w = E.toFun (WellNestedWordProblem.MCFG.value WellNestedWordProblem.MCFG.mixWeight w) := by
  induction w with
  | nil => exact E.zero.symm
  | cons a w ih =>
    change GroupLaw.mul _ (read _ w) = E.toFun (WellNestedWordProblem.MCFG.mixWeight a+WellNestedWordProblem.MCFG.value WellNestedWordProblem.MCFG.mixWeight w)
    rw [ih,E.add]; rfl

theorem no_plane {ev : T→G} (m : Marking ev)
    (orig : IsWellNestedMCFL {w | read ev w=GroupLaw.one}) : ¬ Nonempty (PlaneEmbedding G) := by
  rintro ⟨E⟩
  have rep (a : WellNestedWordProblem.MCFG.Letter) : ∃w, w≠[] ∧ read ev w=(E.toFun ∘ WellNestedWordProblem.MCFG.mixWeight) a := by
    obtain ⟨w,hw⟩ := m.generates ((E.toFun ∘ WellNestedWordProblem.MCFG.mixWeight) a)
    refine ⟨w,?_,hw⟩
    rintro rfl
    exact mix_weight_ne_zero a (E.injective (hw.symm.trans E.zero.symm))
  have other := pull_word_problem m (List.finRange 3) (List.mem_finRange) rep orig
  have eq : {w | read (E.toFun ∘ WellNestedWordProblem.MCFG.mixWeight) w=GroupLaw.one} = WellNestedWordProblem.MCFG.MIX := by
    rw [←WellNestedWordProblem.MCFG.mix_kernel]; ext w
    change read (E.toFun ∘ WellNestedWordProblem.MCFG.mixWeight) w=GroupLaw.one ↔ WellNestedWordProblem.MCFG.value WellNestedWordProblem.MCFG.mixWeight w=0
    rw [plane_word,←E.zero,E.injective.eq_iff]
  exact WellNestedWordProblem.MCFG.mix_not_isWellNestedMCFL (eq ▸ other)

#print axioms no_plane
end WNPlane
