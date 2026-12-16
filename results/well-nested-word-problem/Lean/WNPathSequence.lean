import WNPathGraph

/-! Products of arbitrarily many factors of one idempotent type agree
coefficient-by-coefficient with the action of the route between them. -/
namespace WellNestedWordProblem.PathCoefficients
open WellNestedWordProblem.PathShape WellNestedWordProblem.PathEquations WellNestedWordProblem.InverseLoops WellNestedWordProblem.PathInterpolation
attribute [local instance] WNPlane.projectInstance
variable {I G : Type} [Group G] {s : Shape I}

omit [Group G] in
theorem raw_injective {v : List I} : Function.Injective (Row.raw (G:=G) (v:=v)) := by
  intro p q eq
  induction p with
  | endRow c => cases q with | endRow d => simp [Row.raw] at eq; rw [eq]
  | next c p ih =>
    cases q with
    | next d q =>
      simp only [Row.raw,Raw.cons.injEq] at eq
      obtain ⟨rfl,_,rest⟩ := eq
      rw [ih rest]

theorem fromTuple_injective (s : Shape I) : Function.Injective (Linear.fromTuple (G:=G) s) := by
  intro x y eq
  funext ⟨i,k⟩
  have rows := raw_injective (congrArg (fun u : Linear G I => u.row i) eq)
  have atK := congrArg (fun p : Row G (s.slots i) => p.get k) rows
  simpa only [get_tab] using atK

def sequence (idem : s*s=s) (a c : Gaps s.slots→G) : List (Gaps s.slots→G)→(Gaps s.slots→G)
  | [] => composeIdem idem a c
  | b::bs => composeIdem idem a (sequence idem b c bs)

theorem sequence_inactive (idem : s*s=s) (a c : Gaps s.slots→G) (p) :
    Inactive (base a) (sequence idem a c p) := by
  cases p with
  | nil => exact inactive_result idem a c
  | cons b bs => exact inactive_result idem a (sequence idem b c bs)

theorem sequence_route (idem : s*s=s) (S : Set (Gaps s.slots→G))
    (a c : Closure S) (p : List (Closure S)) :
    sequence idem a.val c.val (p.map Subtype.val)=act (route (edgeLabel idem S) a c p) c.val := by
  induction p generalizing a with
  | nil => exact label_spec idem a.val (base c.val) c.val (fun _ _ => rfl)
  | cons b p ih =>
    change composeIdem idem a.val (sequence idem b.val c.val _) = act (_*route (edgeLabel idem S) b c p) c.val
    rw [act_mul,label_spec idem a.val (base b.val) _ (sequence_inactive idem b.val c.val (p.map Subtype.val)),ih]
    rfl

theorem from_idem (idem : s*s=s) (a b : Gaps s.slots→G) :
    Linear.fromTuple s (composeIdem idem a b)=Linear.fromTuple s a*Linear.fromTuple s b := by
  have eq : composeIdem idem a b=Graph.transport idem (compose (·*·) a b) := by funext ⟨i,k⟩; rfl
  rw [eq,Graph.transport_value,Linear.multiply]

theorem sequence_product (idem : s*s=s) (a c : Gaps s.slots→G) (p : List (Gaps s.slots→G)) :
    Linear.fromTuple s (sequence idem a c p)=((a::p++[c]).map (Linear.fromTuple s)).prod := by
  induction p generalizing a with
  | nil => simp [sequence,from_idem]
  | cons b p ih => simp [sequence,from_idem,ih]

#print axioms sequence_route
#print axioms sequence_product
end WellNestedWordProblem.PathCoefficients
