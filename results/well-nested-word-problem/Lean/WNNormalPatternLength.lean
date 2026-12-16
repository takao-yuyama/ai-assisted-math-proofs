import WNNormalPatternTypes
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.UnitInterval

/-! A triangle-wise arc length counts each arc with its multiplicity and
is unchanged by projection when the local lengths are pulled back. -/

namespace WellNestedWordProblem.Geometry.NormalPattern

open Set
open scoped BigOperators

abbrev EdgePosition := Ioo (0 : ℝ) 1

abbrev LocalLength (E F : Type*) := F → E → E → EdgePosition × EdgePosition → ℝ

variable {E F E' F' P : Type*} {inc : E → F → Prop} {inc' : E' → F' → Prop}

namespace NormalType

variable (s : NormalType inc P) (cost : LocalLength E F)

def germLength (p : P → EdgePosition) (g : Germ inc s.edge) : ℝ :=
  cost g.face (s.edge g.vertex) (s.edge (s.other g).vertex) (p g.vertex, p (s.other g).vertex)

theorem germLength_other (p : P → EdgePosition)
    (symm : ∀ f e d x y, cost f e d (x,y) = cost f d e (y,x)) (g : Germ inc s.edge) :
    s.germLength cost p (s.other g) = s.germLength cost p g := by
  unfold germLength
  rw [s.other_face g, s.other_other g]
  exact symm _ _ _ _ _

/-- Sum over both orientations and divide by two. Distinct abstract arcs
contribute separately even if their images coincide. -/
noncomputable def totalLength [Finite (Germ inc s.edge)] (p : P → EdgePosition) : ℝ := by
  let _ := Fintype.ofFinite (Germ inc s.edge)
  exact (∑ g, s.germLength cost p g) / 2

theorem totalLength_of_eq {t : NormalType inc P} (eq : s = t)
    [Finite (Germ inc s.edge)] [Finite (Germ inc t.edge)] (p : P → EdgePosition) :
    s.totalLength cost p = t.totalLength cost p := by
  subst t
  rfl

theorem totalLength_reindex {Q : Type*} (e : Q ≃ P)
    [Finite (Germ inc s.edge)] [Finite (Germ inc (s.reindex e).edge)] (p : P → EdgePosition) :
    (s.reindex e).totalLength cost (p ∘ e) = s.totalLength cost p := by
  let _ := Fintype.ofFinite (Germ inc (s.reindex e).edge)
  let _ := Fintype.ofFinite (Germ inc s.edge)
  change (∑ g, (s.reindex e).germLength cost (p ∘ e) g) / 2 = (∑ g, s.germLength cost p g) / 2
  apply congrArg (fun x : ℝ => x / 2)
  refine Fintype.sum_equiv (s.reindexGermEquiv e) _ _ (fun g => ?_)
  simp only [germLength,← reindexGermEquiv_other,reindexGermEquiv_vertex,reindexGermEquiv_face,
    reindex_edge,Function.comp_apply]

theorem continuous_totalLength [Finite (Germ inc s.edge)]
    (continuousCost : ∀ f e d, Continuous (cost f e d)) :
    Continuous (s.totalLength cost) := by
  unfold totalLength
  apply Continuous.div_const
  refine continuous_finsetSum _ fun g _ => ?_
  exact (continuousCost _ _ _).comp
    ((continuous_apply g.vertex).prodMk (continuous_apply (s.other g).vertex))

end NormalType

namespace IncidenceCover

variable (π : IncidenceCover inc' inc) (s : NormalType inc' P)

include π in
theorem finite_germs [Finite P] [Finite F] : Finite (Germ inc' s.edge) :=
  Finite.of_injective _ (π.mapGerm_bijective s).injective

/-- Every germ keeps its length after projection if each triangle upstairs
uses the length of the corresponding triangle downstairs. -/
theorem project_totalLength_of_finite_germs [Finite (Germ inc (π.project s).edge)]
    [Finite (Germ inc' s.edge)]
    (cost : LocalLength E F) (p : P → EdgePosition) :
    (π.project s).totalLength cost p =
      s.totalLength (fun f e d => cost (π.face f) (π.edge e) (π.edge d)) p := by
  let _ := Fintype.ofFinite (Germ inc' s.edge)
  let _ := Fintype.ofFinite (Germ inc (π.project s).edge)
  let _ : Finite (Germ inc (π.edge ∘ s.edge)) :=
    inferInstanceAs (Finite (Germ inc (π.project s).edge))
  let _ := Fintype.ofFinite (Germ inc (π.edge ∘ s.edge))
  unfold NormalType.totalLength
  symm
  apply congrArg (fun x : ℝ => x / 2)
  refine Fintype.sum_equiv (π.germEquiv s) _ _ fun g => ?_
  have other : (π.project s).other (π.germEquiv s g) = π.germEquiv s (s.other g) := by
    unfold project
    simp only [Equiv.symm_apply_apply]
  simp only [NormalType.germLength, other]
  rfl

theorem project_totalLength [Finite P] [Finite F] [Finite (Germ inc' s.edge)]
    (cost : LocalLength E F) (p : P → EdgePosition) :
    (π.project s).totalLength cost p =
      s.totalLength (fun f e d => cost (π.face f) (π.edge e) (π.edge d)) p :=
  π.project_totalLength_of_finite_germs s cost p

end IncidenceCover

end WellNestedWordProblem.Geometry.NormalPattern
