import WNPathGapAction
import WNPathLoopGroup

/-! For actual scalar gap coefficients of an idempotent path type, every
element of its loop group acts on the algebraic set with prescribed
inactive coefficients. -/
namespace WellNestedWordProblem.PathCoefficients
open WellNestedWordProblem.PathShape WellNestedWordProblem.PathEquations WellNestedWordProblem.PathInterpolation WellNestedWordProblem.InverseLoops
open MullerSchupp.GrammarDifferences (read)
open TreeAdjoiningLanguages.MonoidWordMarking (Marking)
attribute [local instance] WNPlane.projectInstance
variable {I G T : Type} [Group G] {s : Shape I}

theorem idem_comp_closed (idem : s*s=s) (S : Set (Gaps s.slots→G))
    (paths : ∀x∈S,∀y∈S,composeIdem idem x y∈S) {x y} (hx : x∈Closure S) (hy : y∈Closure S) :
    composeIdem idem x y∈Closure S := by
  let k (j : Gaps s.slots) : Gaps (fun i => (s.slots i).flatMap s.slots) :=
    ⟨j.1,j.2.cast (congrArg (fun l : List I => l.length+1) (flattened idem j.1).symm)⟩
  have comp (a b : Gaps s.slots→G) : composeIdem idem a b=fun j => compose (·*·) a b (k j) := by
    funext ⟨i,j⟩; rfl
  exact (by
    simpa only [eval_polys,comp] using binary_closure (fun j => polys G s.slots s.slots (k j))
      (fun a ha b hb => by simpa only [eval_polys,comp] using paths a ha b hb) hx hy)

def Slice (S : Set (Gaps s.slots→G)) (beta : I→G) : Set (Gaps s.slots→G) :=
  {x | x∈Closure S ∧ Inactive beta x}

theorem slice_closed (S : Set (Gaps s.slots→G)) (beta : I→G) :
    Closure (Slice S beta)=Slice S beta := by
  apply Set.Subset.antisymm _ (WellNestedWordProblem.PathEquations.subset_closure _)
  intro x hx
  have within := closure_mono (show Slice S beta⊆Closure S from fun _ h => h.1) hx
  refine ⟨closure_idem S ▸ within,?_⟩
  intro i dead
  let p : Expr G (Gaps s.slots) := .mul (.inv (.const (beta i))) (.var ⟨i,0⟩)
  have eq := hx p (fun y hy => by simp [p,Expr.eval,hy.2 i dead])
  have test : (beta i)⁻¹*x ⟨i,0⟩=1 := eq
  exact (inv_mul_eq_one.mp test).symm

def base (x : Gaps s.slots→G) (i : I) := x ⟨i,0⟩

noncomputable def edgeLabel (idem : s*s=s) (S : Set (Gaps s.slots→G)) (x y : Closure S) :
    Gaps s.slots→G×G := labelEval x.val (base y.val) (labelPolys idem)

theorem edge_sends (idem : s*s=s) (S : Set (Gaps s.slots→G))
    (paths : ∀x∈S,∀y∈S,composeIdem idem x y∈S) (x y : Closure S) {z}
    (hz : z∈Slice S (base y.val)) : act (edgeLabel idem S x y) z∈Slice S (base x.val) := by
  unfold edgeLabel
  rw [←label_spec idem x.val (base y.val) z hz.2]
  exact ⟨idem_comp_closed idem S paths x.property hz.1,inactive_result idem x.val z⟩

theorem loops_preserve (tf : WNPlane.TorsionFiniteWP) {ev : T→G} (m : Marking ev)
    (wp : WellNestedMCFG.IsWellNestedMCFL {w | read ev w=1})
    (idem : s*s=s) (S : Set (Gaps s.slots→G))
    (paths : ∀x∈S,∀y∈S,composeIdem idem x y∈S)
    (a : Closure S) (u : Gaps s.slots→G×G) (hu : u∈loopGroup (edgeLabel idem S) a) (z) :
    z∈Slice S (base a.val) ↔ act u z∈Slice S (base a.val) := by
  let edge := edgeLabel idem S
  let gen := Set.range (route edge a a)
  have forward (i j : Closure S) (p : List (Closure S)) {y} (h : y∈Slice S (base j.val)) :
      act (route edge i j p) y∈Slice S (base i.val) := by
    induction p generalizing i with
    | nil => exact edge_sends idem S paths i j h
    | cons b p ih =>
      change act (edge i b*route edge b j p) y∈_
      rw [act_mul]
      exact edge_sends idem S paths i b (ih b)
  have hu' : u∈Subgroup.closure gen := by
    change LoopMember edge a u at hu
    induction hu with
    | unit => exact Subgroup.one_mem _
    | loop via => exact Subgroup.subset_closure ⟨via,rfl⟩
    | mul _ _ ih jh => exact Subgroup.mul_mem _ ih jh
    | inv _ ih => exact Subgroup.inv_mem _ ih
  have stable := loop_group tf m wp gen (Slice S (base a.val)) (by
    rintro _ ⟨p,rfl⟩ y hy; exact forward a a p hy) u hu' z
  simpa only [slice_closed] using stable

#print axioms loops_preserve
end WellNestedWordProblem.PathCoefficients
