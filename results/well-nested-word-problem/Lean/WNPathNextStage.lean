import WNPathStages
import WNPathIdempotentWitness

/-! Uniform finite reference sets and parameter lists for the next level
of the forest, chosen simultaneously for every vertex and idempotent type. -/
namespace WellNestedWordProblem.PathCoefficients.Families
open WellNestedWordProblem.PathShape WellNestedWordProblem.PathEquations WellNestedWordProblem.PathInterpolation WellNestedWordProblem.InverseLoops
open MullerSchupp.GrammarDifferences (read)
open TreeAdjoiningLanguages.MonoidWordMarking (Marking)
attribute [local instance] WNPlane.projectInstance
variable {I G V E T : Type} [Group G]

def CanSelect (Good : Block G→Prop) : Prop :=
  ∀ (K : Type) [Finite K] (D : Subgroup (K→G×G)) [Group.FG D],
    ∃ (N : Subgroup D), N.FiniteIndex ∧ ∀[fg : Group.FG N], Good (blockOfLoop D N)

abbrev Idem (I : Type) := {s : Shape I // s*s=s}

def IdemStep (src dst : E→V) (edge : E→Linear G I) (u : V) (e : Idem I)
    (d : Stage G I) (R : Set (Gaps e.val.slots→G)) (P : Set (Block G)) : Prop :=
  let S := Graph.coeffPaths src dst edge u u e.val
  ∀ (A : Type) [Finite A] (target : A→Closure S) (a c : A) (p : List A),
    (∀i,Witness S (d.atShape e.val) d.pool (target i).val) →
    Witness S R P (act (route (edgeLabel e.property S) (target a) (target c) (p.map target)) (target c).val)

private theorem choices [Finite I] (src dst : E→V) (edge : E→Linear G I) (u : V) (e : Idem I)
    (tf : WNPlane.TorsionFiniteWP) {ev : T→G} (m : Marking ev)
    (wp : WellNestedMCFG.IsWellNestedMCFL {w | read ev w=1})
    (Good : Block G→Prop) (select_ : CanSelect Good) (d : Stage G I) (valid : ∀b∈d.pool,Good b) :
    ∃R P, R.Finite ∧ P.Finite ∧ (∀b∈P,Good b) ∧ IdemStep src dst edge u e d R P := by
  classical
  let S := Graph.coeffPaths src dst edge u u e.val
  let refs := d.atShape e.val ∩ Closure S
  let _ : Finite refs := ((d.finiteAt e.val).inter_of_left (Closure S)).to_subtype
  let v (j : refs) : Closure S := ⟨j.val,j.property.2⟩
  let D (j : refs) := referenceGroup e.property S v j
  let _ (j : refs) : Group.FG (D j) := (Group.fg_iff_subgroup_fg _).mpr (reference_fg e.property S v j)
  choose N fi ng using fun j : refs => select_ (Gaps e.val.slots) (D j)
  obtain ⟨R,P,rf,pf,validP,run⟩ := idempotent_witness tf m wp e.property S
    (Graph.idem_paths src dst edge e.property) v N fi d.pool d.finitePool Good valid ng
  refine ⟨R,P,rf,pf,validP,?_⟩
  intro A _ target a c p children
  apply run A target a c p
  intro i
  obtain ⟨F,closed,real,base,mem⟩ := children i
  exact ⟨F,closed,real,⟨⟨F.value F.params.origin,base,closed _⟩,rfl⟩,mem⟩

structure Successor (src dst : E→V) (edge : E→Linear G I) (d next : Stage G I) : Prop where
  oldRef : d.refs⊆next.refs
  oldPool : d.pool⊆next.pool
  binaryRef : d.binary.refs⊆next.refs
  idempotent (u : V) (e : Idem I) : IdemStep src dst edge u e d (next.atShape e.val) next.pool

theorem next_stage [Finite V] [Finite I] (src dst : E→V) (edge : E→Linear G I)
    (tf : WNPlane.TorsionFiniteWP) {ev : T→G} (m : Marking ev)
    (wp : WellNestedMCFG.IsWellNestedMCFL {w | read ev w=1})
    (Good : Block G→Prop) (select_ : CanSelect Good) (d : Stage G I) (valid : ∀b∈d.pool,Good b) :
    ∃next : Stage G I,(∀b∈next.pool,Good b) ∧ Successor src dst edge d next := by
  classical
  let _ := Fintype.ofFinite I
  choose R P rf pf pg useR using fun (u : V) (e : Idem I) => choices src dst edge u e tf m wp Good select_ d valid
  let refs := (d.refs ∪ d.binary.refs) ∪ (⋃u : V,⋃e : Idem I,Linear.fromTuple e.val '' R u e)
  let pool := d.pool ∪ (⋃u : V,⋃e : Idem I,P u e)
  let next : Stage G I := ⟨refs,(d.finiteRefs.union d.binary.finiteRefs).union
    (Set.finite_iUnion (fun u => Set.finite_iUnion (fun e => (rf u e).image _))),
    pool,d.finitePool.union (Set.finite_iUnion (fun u => Set.finite_iUnion (pf u)))⟩
  refine ⟨next,?_,⟨fun _ h => Or.inl (Or.inl h),fun _ h => Or.inl h,fun _ h => Or.inl (Or.inr h),?_⟩⟩
  · intro b hb
    rcases hb with h|h
    · exact valid b h
    · obtain ⟨u,hu⟩ := Set.mem_iUnion.mp h
      obtain ⟨e,he⟩ := Set.mem_iUnion.mp hu
      exact pg u e b he
  · intro u e A _ target a c p children
    apply enlarge (useR u e A target a c p children)
    · exact fun x hx => Or.inr (Set.mem_iUnion.mpr ⟨u,Set.mem_iUnion.mpr ⟨e,⟨x,hx,rfl⟩⟩⟩)
    · exact fun _ hx => Or.inr (Set.mem_iUnion.mpr ⟨u,Set.mem_iUnion.mpr ⟨e,hx⟩⟩)

#print axioms next_stage
end WellNestedWordProblem.PathCoefficients.Families
