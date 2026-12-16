import WNPathWitness
import WNPathSequence

/-! A single finite set of concrete reference substitutions serves all
slot shapes and endpoints at a fixed forest height. -/
namespace WellNestedWordProblem.PathCoefficients.Families
open WellNestedWordProblem.PathShape WellNestedWordProblem.PathEquations
variable {I G V E : Type} [Group G]

structure Stage (G I : Type) [Group G] where
  refs : Set (Linear G I)
  finiteRefs : refs.Finite
  pool : Set (Block G)
  finitePool : pool.Finite

def Stage.atShape (d : Stage G I) (s : Shape I) : Set (Gaps s.slots→G) := Linear.fromTuple s ⁻¹' d.refs

theorem Stage.finiteAt (d : Stage G I) (s : Shape I) : (d.atShape s).Finite :=
  d.finiteRefs.preimage (fromTuple_injective s).injOn

def Stage.Supports (d : Stage G I) (src dst : E→V) (edge : E→Linear G I) (u v : V) (a : Linear G I) : Prop :=
  ∃ s : Shape I,∃ x : Gaps s.slots→G,Linear.fromTuple s x=a ∧
    Witness (Graph.coeffPaths src dst edge u v s) (d.atShape s) d.pool x

theorem Stage.typed (d : Stage G I) (src dst : E→V) (edge : E→Linear G I) {u v : V}
    {a : Linear G I} (support : d.Supports src dst edge u v a) {s : Shape I} (same : a.shape=s) :
    ∃ x : Gaps s.slots→G, Linear.fromTuple s x=a ∧
      Witness (Graph.coeffPaths src dst edge u v s) (d.atShape s) d.pool x := by
  obtain ⟨t,x,eq,h⟩ := support
  have id : t=s := (Linear.shape_fromTuple t x).symm.trans ((congrArg Linear.shape eq).trans same)
  subst t
  exact ⟨x,eq,h⟩

theorem Stage.monotone {src dst : E→V} {edge : E→Linear G I} {d d' : Stage G I}
    (refSub : d.refs⊆d'.refs) (poolSub : d.pool⊆d'.pool) {u v a}
    (h : d.Supports src dst edge u v a) : d'.Supports src dst edge u v a := by
  obtain ⟨s,x,eq,w⟩ := h
  exact ⟨s,x,eq,enlarge w (fun _ hx => refSub hx) poolSub⟩

theorem Stage.base (d : Stage G I) (src dst : E→V) (edge : E→Linear G I) {u v a}
    (actual : Graph.Path src dst edge u v a) (mem : a∈d.refs) : d.Supports src dst edge u v a := by
  have real : a.coeff∈Graph.coeffPaths src dst edge u v a.shape := by
    change Graph.Path _ _ _ _ _ (Linear.fromTuple _ _)
    simpa only [Linear.reconstruct] using actual
  refine ⟨a.shape,a.coeff,Linear.reconstruct a,enlarge (constant_witness _ _ real) ?_ (Set.empty_subset _)⟩
  rintro y rfl
  change Linear.fromTuple a.shape a.coeff∈d.refs
  simpa only [Linear.reconstruct] using mem

def Stage.binary (d : Stage G I) : Stage G I :=
  ⟨Set.image2 (·*·) d.refs d.refs,d.finiteRefs.image2 _ d.finiteRefs,d.pool,d.finitePool⟩

theorem Stage.binary_step {d : Stage G I} (src dst : E→V) (edge : E→Linear G I)
    {u v w : V} {a b : Linear G I} (ha : d.Supports src dst edge u v a) (hb : d.Supports src dst edge v w b) :
    d.binary.Supports src dst edge u w (a*b) := by
  obtain ⟨s,x,rfl,hx⟩ := ha
  obtain ⟨t,y,rfl,hy⟩ := hb
  refine ⟨s*t,compose (·*·) x y,Linear.multiply s t x y,?_⟩
  apply enlarge (binary_witness s t (fun _ pa _ pb => Graph.product src dst edge pa pb) hx hy)
  · rintro _ ⟨u,hu,v,hv,rfl⟩
    exact ⟨_,hu,_,hv,(Linear.multiply s t u v).symm⟩
  · exact Set.union_subset (fun _ h => h) (fun _ h => h)

#print axioms Stage.binary_step
end WellNestedWordProblem.PathCoefficients.Families
