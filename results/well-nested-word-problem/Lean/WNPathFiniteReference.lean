import WNPathCorrections

/-! The reference value at an idempotent node ranges over a finite set
independent of the number of children. The new variable belongs to a
specified finite-index subgroup of a finitely generated loop group. -/
namespace WellNestedWordProblem.PathCoefficients
open WellNestedWordProblem.PathShape WellNestedWordProblem.PathEquations WellNestedWordProblem.PathInterpolation WellNestedWordProblem.InverseLoops
attribute [local instance] WNPlane.projectInstance
variable {I G V W : Type} [Group G]

theorem route_map (edge : W→W→G) (v : V→W) (a c : V) (p : List V) :
    route (fun i j => edge (v i) (v j)) a c p=route edge (v a) (v c) (p.map v) := by
  induction p generalizing a with
  | nil => rfl
  | cons k p ih => simp only [route,List.map_cons,ih]

theorem loop_inclusion (edge : W→W→G) (v : V→W) (a : V) :
    loopGroup (fun i j => edge (v i) (v j)) a≤loopGroup edge (v a) := by
  intro x mem
  change LoopMember _ _ _ at mem ⊢
  induction mem with
  | unit => exact .unit
  | loop p => rw [route_map]; exact .loop _
  | mul _ _ ih jh => exact .mul ih jh
  | inv _ ih => exact .inv ih

private theorem representatives (J : Subgroup G) [J.FiniteIndex] :
    ∃ R : Set G, R.Finite ∧ ∀ b : G,∃ r∈R, ∃ y : J, b=r*y.val := by
  classical
  let rep (q : G⧸J) : G := q.out
  refine ⟨Set.range rep,Set.finite_range rep,fun b => ?_⟩
  let q : G⧸J := b
  have same : (↑(rep q) : G⧸J)=↑b := Quotient.out_eq q
  refine ⟨rep q,⟨q,rfl⟩,⟨(rep q)⁻¹*b,QuotientGroup.eq.mp same⟩,?_⟩
  simp

variable {s : Shape I} (idem : s*s=s) (S : Set (Gaps s.slots→G)) (v : V→Closure S)

noncomputable def referenceGroup (a : V) := loopGroup (fun i j => edgeLabel idem S (v i) (v j)) a

theorem reference_fg [Finite V] (a : V) : (referenceGroup idem S v a).FG :=
  loop_fg _ a

theorem finite_references [Finite V] (J : (a : V)→Subgroup (referenceGroup idem S v a))
    (fin : ∀a,(J a).FiniteIndex) :
    ∃ R : Set (Gaps s.slots→G),R.Finite ∧ ∀ (a c : V) (p : List V),
      ∃ r : referenceGroup idem S v a,∃ y : J a,
        route (edgeLabel idem S) (v a) (v c) (p.map v)*(edgeLabel idem S (v a) (v c))⁻¹=r.val*y.val.val ∧
        act r.val (composeIdem idem (v a).val (v c).val)∈R := by
  classical
  let D := referenceGroup idem S v
  choose reps finiteRep rep using fun a => @representatives (D a) _ (J a) (fin a)
  let R := ⋃ a : V, ⋃ c : V, (fun r : D a => act r.val (composeIdem idem (v a).val (v c).val)) '' reps a
  refine ⟨R,Set.finite_iUnion (fun a => Set.finite_iUnion (fun c => (finiteRep a).image _)),?_⟩
  intro a c p
  let edge := fun i j => edgeLabel idem S (v i) (v j)
  let b : D a := ⟨route edge a c p*(edge a c)⁻¹,parallel_path_quotient edge a c p []⟩
  obtain ⟨r,mem,y,eq⟩ := rep a b
  refine ⟨r,y,?_,Set.mem_iUnion.mpr ⟨a,Set.mem_iUnion.mpr ⟨c,⟨r,mem,rfl⟩⟩⟩⟩
  rw [←route_map]
  exact congrArg Subtype.val eq

#print axioms reference_fg
#print axioms finite_references
end WellNestedWordProblem.PathCoefficients
