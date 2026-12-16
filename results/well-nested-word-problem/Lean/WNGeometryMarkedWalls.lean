import WNGeometryConeSequence

/-! Quasiconvex subgroups fixing vertices of the actual dual in the
principal component are virtually free. Combined with the marked
grammar this produces a finite family of such walls in the original group. -/
namespace WellNestedWordProblem.Geometry.Walls
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open MullerSchupp.GrammarDifferences (read)
open WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.Relative WellNestedWordProblem.Geometry.Electric WellNestedWordProblem.Geometry.Itineraries WellNestedWordProblem.Geometry.Layers
attribute [local instance] Electric.Combing.toGroup
variable {G T J I:Type} [GroupLaw G] {ev:T→G} {A:Axes G J I}

theorem fixed_quasiconvex_subgroup (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
    (H:Subgroup G) (P:Nat) (qH:IsQuasiconvex m H P) (hf:FreeSub H)
    (w R:Nat) (pos:1≤R) (seeds:List (Set G))
    (whole:∀o,¬Neighborhood m (·∈H) w o →
      (Outer (Subtype.val:RipsLetter m R→G) (Neighborhood m (·∈H) w) o:Set G)∈orbits seeds)
    (block:∀a:Arc (wordDistance m),∀i≤a.n,a.v i=1 →
      ¬WalkIn (MullerSchupp.Layers.Edge (Subtype.val:RipsLetter m R→G))
        (fun x=>¬Neighborhood m (·∈H) w x) a.last a.first)
    (u:Orientation seeds) (reachable:(dualGraph seeds).Reachable (principal seeds 1) u)
    (V:Subgroup G) (fixes:V≤orientationStabilizer u) (Q:Nat) (qc:IsQuasiconvex m V Q) :
    FreeSub V := by
  by_contra non
  obtain ⟨x,xV,long,avoid⟩ := Product.cone_sequence m C hyp V H Q P qc qH hf non
  obtain ⟨r,k,base,kV,iso,close,escape⟩ := ray_of_bounded_products m V H Q qc x xV long (by
    intro z
    obtain ⟨K,N,bounded⟩ := avoid z
    refine ⟨K,N,?_⟩
    intro n hn h hh
    have b := bounded n hn h hh
    unfold Product.gp Product.mag at b
    omega)
  exact no_fixed_escaping_ray m H w R pos seeds whole block u reachable r k
    (base ▸ (orientationStabilizer u).one_mem) (fun i=>fixes (kV i)) iso Q close (fun z=>escape z (w+Q))

/-- From the grammar, its endpoint matching, and the normalized peripheral
family: a discrete wallspace with finitely many orbits, quasiconvex
virtually free wall stabilizers, and virtually free quasiconvex subgroups
in every dual vertex stabilizer of the principal component. -/
theorem marked_grammar_walls (m:Marking ev) (P:Presentation A) (sound:SoundReps A P)
    (big:Powers.BigPowers A.gen) (wp:WellNestedMCFG.IsWellNestedMCFL {w | read ev w=GroupLaw.one})
    {a b k K:Nat} (law:MarkedPolygonLaw (MullerSchupp.Layers.Edge ev) (metric m P) a b k K) :
    ∃seeds:List (Set G),
      (∀U∈seeds,(∃Q,IsQuasiconvex m (wallGroup U) Q) ∧ FreeSub (wallGroup U)) ∧
      (∀x y:G,{U | U∈orbits seeds ∧ changes x y U}.Finite) ∧
      ∀u:Orientation seeds,(dualGraph seeds).Reachable (principal seeds 1) u →
        ∀V:Subgroup G,V≤orientationStabilizer u → ∀Q,IsQuasiconvex m V Q → FreeSub V := by
  obtain ⟨⟨B,blocked⟩,embedded,C,hyp⟩ := OrdinaryHyperbolicity.marked_grammar_geometry m P sound big wp law
  obtain ⟨H,⟨Q,qH⟩,hf,w,seeds,stabs,discrete,whole,block,_⟩ :=
    separating_wall_data m P sound big embedded C hyp B blocked
  exact ⟨seeds,stabs,discrete,fixed_quasiconvex_subgroup m C hyp H Q qH hf w (2*C+1) (by omega) seeds whole block⟩

#print axioms fixed_quasiconvex_subgroup
#print axioms marked_grammar_walls
end WellNestedWordProblem.Geometry.Walls
