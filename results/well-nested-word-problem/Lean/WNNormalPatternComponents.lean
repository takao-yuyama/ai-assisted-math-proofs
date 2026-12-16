import WNNormalPatternTypes
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fintype.Card

/-! The connected components of a normal pattern and deletion of one
component. Projection of a pattern preserves its abstract arc graph. -/

namespace WellNestedWordProblem.Geometry.NormalPattern

open Set SimpleGraph

variable {E F P Q : Type*} {inc : E → F → Prop}

namespace NormalType

variable (s : NormalType inc P)

/-- The underlying adjacency of the normal arcs. The full type retains the arc germs. -/
def arcGraph : SimpleGraph P where
  Adj p q := ∃ g : Germ inc s.edge, g.vertex = p ∧ (s.other g).vertex = q
  symm := ⟨fun _ _ ⟨g, hp, hq⟩ => ⟨s.other g, hq, by rw [s.other_other g, hp]⟩⟩
  loopless := ⟨fun _ ⟨g, hp, hq⟩ => s.other_edge g (congrArg s.edge (hq.trans hp.symm))⟩

theorem adj_other (g : Germ inc s.edge) : s.arcGraph.Adj g.vertex (s.other g).vertex :=
  ⟨g, rfl, rfl⟩

/-- Renumbering a normal pattern preserves its arc graph. -/
def reindexArcGraphIso (e : Q ≃ P) : (s.reindex e).arcGraph ≃g s.arcGraph where
  toEquiv := e
  map_rel_iff' := by
    intro u w
    constructor
    · rintro ⟨g,first,second⟩
      let h := (s.reindexGermEquiv e).symm g
      have equal : s.reindexGermEquiv e h = g := (s.reindexGermEquiv e).apply_symm_apply g
      refine ⟨h,e.injective ?_,e.injective ?_⟩
      · change (s.reindexGermEquiv e h).vertex = e u
        rw [equal]
        exact first
      · change (s.reindexGermEquiv e ((s.reindex e).other h)).vertex = e w
        rw [s.reindexGermEquiv_other,equal]
        exact second
    · rintro ⟨g,first,second⟩
      refine ⟨s.reindexGermEquiv e g,congrArg e first,?_⟩
      rw [← s.reindexGermEquiv_other,s.reindexGermEquiv_vertex,second]

theorem preconnected_reindex_iff (e : Q ≃ P) :
    (s.reindex e).arcGraph.Preconnected ↔ s.arcGraph.Preconnected := by
  let iso := s.reindexArcGraphIso e
  exact ⟨fun joined => joined.map iso.toHom iso.surjective,
    fun joined => joined.map iso.symm.toHom iso.symm.surjective⟩

theorem propagate_on_component {T : P → Prop} {p q : P}
    (reachable : s.arcGraph.Reachable p q) (initial : T p)
    (step : ∀ g : Germ inc s.edge, T g.vertex → T (s.other g).vertex) : T q := by
  obtain ⟨walk⟩ := reachable
  induction walk with
  | nil => exact initial
  | cons adj _ ih =>
    apply ih
    obtain ⟨g, u, v⟩ := adj
    exact v ▸ (step g (u.symm ▸ initial))

variable (U : Set P)

private def forgetGerm (g : Germ inc (fun p : U => s.edge p.val)) : Germ inc s.edge :=
  ⟨(g.vertex.val, g.face), g.property⟩

/-- Restrict the normal type to a union of connected components. -/
def restrict (closed : ∀ g : Germ inc s.edge, g.vertex ∈ U → (s.other g).vertex ∈ U) :
    NormalType inc U where
  edge p := s.edge p.val
  other g :=
    let h := s.other (s.forgetGerm U g)
    ⟨(⟨h.vertex, closed (s.forgetGerm U g) g.vertex.property⟩, h.face), h.property⟩
  other_other g := by
    let h := s.forgetGerm U g
    exact Subtype.ext (Prod.ext (Subtype.ext (congrArg Germ.vertex (s.other_other h)))
      (congrArg Germ.face (s.other_other h)))
  other_face g := s.other_face (s.forgetGerm U g)
  other_edge g := s.other_edge (s.forgetGerm U g)

@[simp] theorem restrict_edge (closed) (p : U) : (s.restrict U closed).edge p = s.edge p.val := rfl

/-- Delete one component while retaining the original labels and arc germs everywhere else. -/
def eraseComponent (p : P) : NormalType inc {q : P | ¬ s.arcGraph.Reachable p q} :=
  s.restrict _ (fun g left right => left (right.trans (s.adj_other g).symm.reachable))

theorem eraseComponent_card_lt [Fintype P] (p : P)
    [Fintype {q : P | ¬ s.arcGraph.Reachable p q}] :
    Fintype.card {q : P | ¬ s.arcGraph.Reachable p q} < Fintype.card P :=
  Fintype.card_subtype_lt (x := p) (not_not_intro (Reachable.refl p))

end NormalType

variable {E' F' : Type*} {inc' : E' → F' → Prop}

namespace IncidenceCover

variable (π : IncidenceCover inc' inc) (s : NormalType inc' P)

theorem project_other (g : Germ inc' s.edge) :
    (π.project s).other (π.germEquiv s g) = π.germEquiv s (s.other g) := by
  change (π.germEquiv s) (s.other ((π.germEquiv s).symm ((π.germEquiv s) g))) = _
  rw [Equiv.symm_apply_apply]

/-- The underlying connected components of a normal type do not change after projection. -/
theorem project_arcGraph : (π.project s).arcGraph = s.arcGraph := by
  ext p q
  constructor
  · rintro ⟨g,hp,hq⟩
    let h := (π.germEquiv s).symm g
    have map : π.germEquiv s h = g := (π.germEquiv s).apply_symm_apply _
    rw [← map] at hp hq
    rw [π.project_other s] at hq
    exact ⟨h,hp,hq⟩
  · rintro ⟨g,hp,hq⟩
    refine ⟨π.germEquiv s g, hp, ?_⟩
    rw [π.project_other s]
    exact hq

end IncidenceCover

end WellNestedWordProblem.Geometry.NormalPattern
