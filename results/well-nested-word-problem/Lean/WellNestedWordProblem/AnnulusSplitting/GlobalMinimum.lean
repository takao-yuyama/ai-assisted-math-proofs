import WellNestedWordProblem.AnnulusSplitting.EssentialNormalPattern
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! The least weight and then least hyperbolic length can be attained
simultaneously over a collection of cyclic covers of the same marked
complex. There are finitely many projected types at the least weight,
and the length of a type at given positions is independent of its lift. -/
namespace WellNestedWordProblem.AnnulusSplitting.Tracks

open Set WellNestedWordProblem.GraphEnds WNExternal.OpenAI.Polyhedron
open WellNestedWordProblem.AnnulusSplitting.Presentation WellNestedWordProblem.Geometry.NormalPattern WellNestedWordProblem.Geometry.RayBoundary
open MullerSchupp.CenterGeometry (Marking)
attribute [local instance] WNPlane.projectInstance cosetAction cosetTopology
local instance instDiscreteTopologyVertex_wNAnnulusGlobalMinimum {G : Type} [Group G] {a : G} : DiscreteTopology (Geometry.Schreier.Vertex a) := ⟨rfl⟩

variable {V G T : Type} [Fintype V] [DecidableEq V] [Group G] {ev : T → G}
variable {K : AbstractSimplicialComplex V} (v : Voltage K G)

/-- The least local complexities give a simultaneous minimum over every
eligible cyclic cover, since the projected types of least weight form a
finite set. -/
theorem exists_hyperbolic_minimizer_across_cyclic_covers
    (eligible : Set G) (nonempty : eligible.Nonempty)
    (allowed : ∀ (a : eligible) (n : ℕ),
      NormalType (LiftIncidence v (Geometry.Schreier.Vertex a.val)) (Fin n) → Prop)
    (minimum : ∀ a : eligible,
      ∃ (n : ℕ) (s : NormalType (LiftIncidence v (Geometry.Schreier.Vertex a.val)) (Fin n)) (p : Positions n),
        allowed a n s ∧
        (∀ (k : ℕ) (r : NormalType (LiftIncidence v (Geometry.Schreier.Vertex a.val)) (Fin k)),
          allowed a k r → n ≤ k) ∧
        ∀ (r : NormalType (LiftIncidence v (Geometry.Schreier.Vertex a.val)) (Fin n)) q, allowed a n r →
          hyperbolicLength K n ((LiftedCell.incidenceCover v (Geometry.Schreier.Vertex a.val)).project s) p ≤
            hyperbolicLength K n ((LiftedCell.incidenceCover v (Geometry.Schreier.Vertex a.val)).project r) q) :
    ∃ (a : eligible) (n : ℕ) (s : NormalType (LiftIncidence v (Geometry.Schreier.Vertex a.val)) (Fin n))
      (p : Positions n), allowed a n s ∧
      (∀ (c : eligible) (k : ℕ) (r : NormalType (LiftIncidence v (Geometry.Schreier.Vertex c.val)) (Fin k)),
        allowed c k r → n ≤ k) ∧
      ∀ (c : eligible) (r : NormalType (LiftIncidence v (Geometry.Schreier.Vertex c.val)) (Fin n)) (q : Positions n),
        allowed c n r →
        hyperbolicLength K n ((LiftedCell.incidenceCover v (Geometry.Schreier.Vertex a.val)).project s) p ≤
          hyperbolicLength K n ((LiftedCell.incidenceCover v (Geometry.Schreier.Vertex c.val)).project r) q := by
  classical
  let Pattern (a : eligible) (n : ℕ) := NormalType (LiftIncidence v (Geometry.Schreier.Vertex a.val)) (Fin n)
  let project (a : eligible) {n : ℕ} (s : Pattern a n) :=
    (LiftedCell.incidenceCover v (Geometry.Schreier.Vertex a.val)).project s
  let cost (a : eligible) {n : ℕ} (s : Pattern a n) (p : Positions n) :=
    hyperbolicLength K n (project a s) p
  have exists_weight : ∃ (n : ℕ) (a : eligible) (s : Pattern a n), allowed a n s := by
    obtain ⟨a,ha⟩ := nonempty
    obtain ⟨n,s,_,ok,_,_⟩ := minimum ⟨a,ha⟩
    exact ⟨n,⟨a,ha⟩,s,ok⟩
  let n := Nat.find exists_weight
  have leastWeight (a : eligible) (k : ℕ) (s : Pattern a k)
      (ok : allowed a k s) : n ≤ k := Nat.find_min' exists_weight ⟨a,s,ok⟩
  let Types := {τ : NormalType (cellIncidence (K := K)) (Fin n) //
    ∃ (a : eligible) (s : Pattern a n), allowed a n s ∧ project a s = τ}
  have typesNonempty : Nonempty Types := by
    obtain ⟨a,s,ok⟩ := Nat.find_spec exists_weight
    exact ⟨⟨project a s,a,s,ok,rfl⟩⟩
  have liftType (τ : Types) :
      ∃ (a : eligible) (s : Pattern a n), allowed a n s ∧ project a s = τ.val :=
    τ.property
  choose cover representative essential projects using liftType
  have minAtWeight (τ : Types) :
      ∃ (s : Pattern (cover τ) n) (p : Positions n), allowed (cover τ) n s ∧
        ∀ (r : Pattern (cover τ) n) q, allowed (cover τ) n r →
          cost (cover τ) s p ≤ cost (cover τ) r q := by
    obtain ⟨k,s,p,ok,least,shortest⟩ := minimum (cover τ)
    have eq : k = n := le_antisymm (least n (representative τ) (essential τ)) (leastWeight _ k s ok)
    subst k
    exact ⟨s,p,ok,shortest⟩
  choose pattern position good shortest using minAtWeight
  let _ : Fintype Types := Fintype.ofFinite Types
  let value (τ : Types) := cost (cover τ) (pattern τ) (position τ)
  have haveType : (Finset.univ : Finset Types).Nonempty := ⟨typesNonempty.some,Finset.mem_univ _⟩
  obtain ⟨τ,_,smallest⟩ := Finset.exists_min_image Finset.univ value haveType
  refine ⟨cover τ,n,pattern τ,position τ,good τ,leastWeight,fun a r q ok => ?_⟩
  let ρ : Types := ⟨project a r,a,r,ok,rfl⟩
  have cmp := shortest ρ (representative ρ) q (essential ρ)
  change value ρ ≤ hyperbolicLength K n (project (cover ρ) (representative ρ)) q at cmp
  rw [projects ρ] at cmp
  exact (smallest ρ (Finset.mem_univ _)).trans cmp

/-- Each eligible cover has a finite essential cut. Weight and length
are compared with patterns from every eligible cover. -/
theorem exists_edgeEssential_minimizer_across_cyclic_covers
    [SimplyConnectedSpace (RegularCover v)]
    (m : Marking ev) (one : OneEnded ev) (connected : (baseGraph K).Preconnected) {b : V}
    (loops : ∀ t : T, ∃ w : (baseGraph K).Walk b b, walkValue v w = ev t)
    (eligible : Set G) (nonempty : eligible.Nonempty)
    (hasCut : ∀ a ∈ eligible, ∃ S, FiniteCut (liftedGraph v a) S) :
    ∃ (a : eligible) (n : ℕ) (s : NormalType (LiftIncidence v (Geometry.Schreier.Vertex a.val)) (Fin n))
      (p : Positions n), EssentialForEdgePaths v a.val s ∧
      (∀ (c : eligible) (k : ℕ) (r : NormalType (LiftIncidence v (Geometry.Schreier.Vertex c.val)) (Fin k)),
        EssentialForEdgePaths v c.val r → n ≤ k) ∧
      ∀ (c : eligible) (r : NormalType (LiftIncidence v (Geometry.Schreier.Vertex c.val)) (Fin n)) (q : Positions n),
        EssentialForEdgePaths v c.val r →
        hyperbolicLength K n ((LiftedCell.incidenceCover v (Geometry.Schreier.Vertex a.val)).project s) p ≤
          hyperbolicLength K n ((LiftedCell.incidenceCover v (Geometry.Schreier.Vertex c.val)).project r) q := by
  apply exists_hyperbolic_minimizer_across_cyclic_covers v eligible nonempty
    (fun a _ s => EssentialForEdgePaths v a.val s)
  intro a
  obtain ⟨S,cut⟩ := hasCut a.val a.property
  exact exists_edgeEssential_hyperbolic_minimizer v a.val m one connected loops cut

end WellNestedWordProblem.AnnulusSplitting.Tracks

#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.exists_hyperbolic_minimizer_across_cyclic_covers
#print axioms WellNestedWordProblem.AnnulusSplitting.Tracks.exists_edgeEssential_minimizer_across_cyclic_covers
