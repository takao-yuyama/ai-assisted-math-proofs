import WNPathIdempotentLoops

/-! The idempotent-node correction acts on actual gap coefficients, stays
in the prescribed equational closure, and recovers both the long product
and its finite-reference value at the two designated parameter choices. -/
namespace WellNestedWordProblem.PathCoefficients
open WellNestedWordProblem.PathShape WellNestedWordProblem.PathEquations WellNestedWordProblem.PathInterpolation WellNestedWordProblem.InverseLoops
open MullerSchupp.GrammarDifferences (read)
open TreeAdjoiningLanguages.MonoidWordMarking (Marking)
attribute [local instance] WNPlane.projectInstance
variable {I G T : Type} [Group G] {s : Shape I} (idem : s*s=s) (S : Set (Gaps s.slots→G))

private abbrev EdgeGroup (s : Shape I) (G : Type) := Gaps s.slots→G×G

noncomputable def corrected (a c a₀ : Closure S) (via : List (Closure S)) (b₀ r z : EdgeGroup s G) : Gaps s.slots→G :=
  let edge := edgeLabel idem S
  let b := route edge a c via*(edge a c)⁻¹
  let d := edge a a₀*(edge a₀ a₀)⁻¹
  act (correction b d b₀ r z) (composeIdem idem a.val c.val)

theorem correction_closed (tf : WNPlane.TorsionFiniteWP) {ev : T→G} (m : Marking ev)
    (wp : WellNestedMCFG.IsWellNestedMCFL {w | read ev w=1})
    (paths : ∀x∈S,∀y∈S,composeIdem idem x y∈S)
    (a c a₀ : Closure S) (via : List (Closure S))
    (b₀ r z : loopGroup (edgeLabel idem S) a₀) :
    corrected idem S a c a₀ via b₀.val r.val z.val∈Slice S (base a.val) := by
  let edge := edgeLabel idem S
  let b := route edge a c via*(edge a c)⁻¹
  let d := edge a a₀*(edge a₀ a₀)⁻¹
  have hb : LoopMember edge a b := parallel_path_quotient edge a c via []
  have h := correction_mem edge a a₀ hb b₀.property r.property z.property
  apply (loops_preserve tf m wp idem S paths a (correction b d b₀.val r.val z.val) h _).mp
  exact ⟨idem_comp_closed idem S paths a.property c.property,inactive_result idem a.val c.val⟩

theorem correction_recovers (a c a₀ : Closure S) (via : List (Closure S))
    (b₀ r y : EdgeGroup s G) (hy : b₀=r*y) :
    corrected idem S a c a₀ via b₀ r y=act (route (edgeLabel idem S) a c via) c.val := by
  let edge := edgeLabel idem S
  have direct : composeIdem idem a.val c.val=act (edge a c) c.val :=
    label_spec idem a.val (base c.val) c.val (fun _ _ => rfl)
  unfold corrected
  change act (correction _ _ b₀ r y) (composeIdem idem a.val c.val)=_
  rw [direct,←act_mul]
  exact congrArg (fun u => act u c.val) (recover_route edge a c via _ b₀ r y hy)

theorem correction_reference (a c : Closure S) (via : List (Closure S)) (r : EdgeGroup s G) :
    let edge := edgeLabel idem S
    let b₀ := route edge a c via*(edge a c)⁻¹
    corrected idem S a c a via b₀ r 1=act r (composeIdem idem a.val c.val) := by
  dsimp only [corrected]
  rw [mul_inv_cancel]
  exact congrArg (fun u => act u (composeIdem idem a.val c.val)) (restore_reference _ r)

#print axioms correction_closed
#print axioms correction_recovers
#print axioms correction_reference
end WellNestedWordProblem.PathCoefficients
