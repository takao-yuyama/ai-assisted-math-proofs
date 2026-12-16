import WNSubstitutionMonoid
import WNPathIdempotentLoops

/-! Paths in a graph labelled by actual normalized linear substitutions.
The composition and loop hypotheses used by the interpolation lemmas
follow from concatenation of these paths. -/
namespace WellNestedWordProblem.PathCoefficients.Graph
open WellNestedWordProblem.PathShape WellNestedWordProblem.PathEquations WellNestedWordProblem.InverseLoops WellNestedWordProblem.PathInterpolation
open TreeAdjoiningLanguages.MonoidWordMarking (Marking)
open MullerSchupp.GrammarDifferences (read)
attribute [local instance] WNPlane.projectInstance
variable {I G T V E : Type} [Group G]

inductive Path (src dst : E→V) (edge : E→Linear G I) : V→V→Linear G I→Prop
  | empty (v : V) : Path src dst edge v v 1
  | step (e : E) {v : V} {a : Linear G I} (tail : Path src dst edge (dst e) v a) :
      Path src dst edge (src e) v (edge e*a)

variable (src dst : E→V) (edge : E→Linear G I)

theorem append {u v w : V} {a b : Linear G I}
    (p : Path src dst edge u v a) (q : Path src dst edge v w b) : Path src dst edge u w (a*b) := by
  induction p with
  | empty => simpa using q
  | step e _ ih => simpa [mul_assoc] using Path.step e (ih q)

def coeffPaths (u v : V) (s : Shape I) : Set (Gaps s.slots→G) :=
  {x | Path src dst edge u v (Linear.fromTuple s x)}

theorem product {u v w : V} {s t : Shape I} {x y}
    (p : x∈coeffPaths src dst edge u v s) (q : y∈coeffPaths src dst edge v w t) :
    compose (·*·) x y∈coeffPaths src dst edge u w (s*t) := by
  change Path _ _ _ _ _ (Linear.fromTuple _ _)
  rw [Linear.multiply]
  exact append src dst edge p q

def transport {s t : Shape I} (eq : s=t) (x : Gaps s.slots→G) : Gaps t.slots→G :=
  fun j => x ⟨j.1,j.2.cast (congrArg (fun z : Shape I => (z.slots j.1).length+1) eq.symm)⟩

omit [Group G] in
theorem transport_value {s t : Shape I} (eq : s=t) (x : Gaps s.slots→G) :
    Linear.fromTuple t (transport eq x)=Linear.fromTuple s x := by
  subst t
  have e : transport (rfl : s=s) x=x := by funext ⟨i,k⟩; rfl
  rw [e]

theorem idem_paths {v : V} {s : Shape I} (idem : s*s=s) :
    ∀x∈coeffPaths src dst edge v v s,∀y∈coeffPaths src dst edge v v s,
      composeIdem idem x y∈coeffPaths src dst edge v v s := by
  intro x hx y hy
  have eq : composeIdem idem x y=transport idem (compose (·*·) x y) := by funext ⟨i,k⟩; rfl
  change Path _ _ _ _ _ (Linear.fromTuple _ _)
  rw [eq,transport_value,Linear.multiply]
  exact append src dst edge hx hy

theorem graph_loops {v : V} {s : Shape I} (idem : s*s=s)
    (tf : WNPlane.TorsionFiniteWP) {ev : T→G} (m : Marking ev)
    (wp : WellNestedMCFG.IsWellNestedMCFL {w | read ev w=1}) :
    let S := coeffPaths src dst edge v v s
    ∀ (a : Closure S) (u : Gaps s.slots→G×G),u∈loopGroup (edgeLabel idem S) a →
      ∀ z,z∈Slice S (base a.val) ↔ act u z∈Slice S (base a.val) := by
  exact fun a u hu z => loops_preserve tf m wp idem _ (idem_paths src dst edge idem) a u hu z

#print axioms graph_loops
end WellNestedWordProblem.PathCoefficients.Graph
