import WNFixedAction
import WNLocalAction
import Mathlib.GroupTheory.Subgroup.Centralizer

/-! For an actual finitely generated normalizing subgroup, all input to
the finite-action argument except the quotient growth bound is supplied
by the well-nested word problem and local finiteness. -/
namespace WellNestedWordProblem.NormalizerReduction
open WellNestedWordProblem.ConjugateOrbits WNPlane WellNestedWordProblem.FixedAction PolynomialGrowth
open TreeAdjoiningLanguages.MonoidWordMarking (Marking)
open MullerSchupp.GrammarDifferences (read)
attribute [local instance] projectInstance
variable {G T : Type} [Group G]

def action (F K : Subgroup G) (norm : F≤Subgroup.normalizer (K:Set G)) : F →* MulAut K :=
  K.normalizerMonoidHom.comp (Subgroup.inclusion norm)

theorem data_of_word_problem {ev : T→G} (m : Marking ev) (wp : WellNestedMCFG.IsWellNestedMCFL {w | read ev w=1})
    (F K : Subgroup G) (fg : F.FG) (norm : F≤Subgroup.normalizer (K:Set G))
    (loc : ∀ J : Subgroup G, J≤K → J.FG → Finite J) :
    (∀x : K, (Set.range (fun g:F => (action F K norm g) x)).Finite) ∧
    IsMulTorsion (F ⧸ almost (action F K norm)) := by
  classical
  obtain ⟨S,gens⟩ := fg
  have normalizes (x : G) (hx : x∈S) : x∈Subgroup.normalizer (K:Set G) :=
    norm (gens ▸ Subgroup.subset_closure (k:=(S:Set G)) hx)
  constructor
  · intro x
    obtain ⟨J,fin,_,base,normal⟩ := finite_invariant m wp S.finite_toSet (Set.finite_singleton x.val) K
      normalizes (Set.singleton_subset_iff.mpr x.property) loc
    have left : (J:Set G).Finite := Set.toFinite _
    apply (left.preimage (f := K.subtype) K.subtype_injective.injOn).subset
    rintro _ ⟨g,rfl⟩
    change (g:G)*(x:G)*(g:G)⁻¹∈J
    have hg : (g:G) ∈ Subgroup.closure (S:Set G) := gens.symm ▸ g.property
    have ng := normal hg
    exact (Subgroup.mem_normalizer_iff.mp ng x.val).mp (base (Set.mem_singleton x.val))
  · apply quotient_torsion
    intro g
    obtain ⟨M,pos,central⟩ := action_power m wp K loc g.val (norm g.property)
    apply isOfFinOrder_iff_pow_eq_one.mpr
    refine ⟨M,pos,?_⟩
    rw [←map_pow]
    apply MulEquiv.ext
    intro x
    apply Subtype.ext
    change (g:G)^M*(x:G)*((g:G)^M)⁻¹=x
    rw [(central _ x.property).eq,mul_inv_cancel_right]

theorem finite_action_of_growth {ev : T→G} (m : Marking ev) (wp : WellNestedMCFG.IsWellNestedMCFL {w | read ev w=1})
    (F K : Subgroup G) (fg : F.FG) (norm : F≤Subgroup.normalizer (K:Set G))
    (loc : ∀ J : Subgroup G, J≤K → J.FG → Finite J)
    (growth : HasPolynomialGrowth (F ⧸ almost (action F K norm))) : Finite (action F K norm).range := by
  let _ : Group.FG F := (Group.fg_iff_subgroup_fg F).mpr fg
  obtain ⟨orbits,torsion⟩ := data_of_word_problem m wp F K fg norm loc
  exact finite_image _ orbits (finite_of_polynomial_torsion growth torsion)

#print axioms data_of_word_problem
#print axioms finite_action_of_growth
end WellNestedWordProblem.NormalizerReduction
