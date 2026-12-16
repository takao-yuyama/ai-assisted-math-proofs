import WNBranchValues
import WNPathGraph

/-! The finite red-branch graph of a grammar. Each productive rule has
one fixed tuple of derivable siblings. Every graph path sends every
derivable tuple at its target to a derivable tuple at its source. -/
namespace WellNestedWordProblem.PathCoefficients.Branch
open WellNestedMCFG WellNestedWordProblem.OrderedBranch
variable {T N G : Type} [Group G]

def Productive (Γ : Grammar T N) := {p : Γ.rules // ∃args,List.Forall₂ Γ.Derives p.val.body args}

instance instFiniteProductive (Γ : Grammar T N) : Finite (Productive Γ) := by
  let _ : Finite Γ.rules := Γ.rules_finite.to_subtype
  unfold Productive
  infer_instance

abbrev Slot (Γ : Grammar T N) := (p : Productive Γ) × Fin p.val.val.body.length

def names (Γ : Grammar T N) : Set N := insert Γ.start
  (Set.range (fun p : Productive Γ => p.val.val.head) ∪ Set.range (fun e : Slot Γ => e.1.val.val.body[e.2]))

abbrev Vertex (Γ : Grammar T N) := ↥(names Γ)

instance instFiniteVertex (Γ : Grammar T N) : Finite (Vertex Γ) :=
  ((Set.finite_range (fun p : Productive Γ => p.val.val.head)).union
    (Set.finite_range (fun e : Slot Γ => e.1.val.val.body[e.2])) |>.insert Γ.start).to_subtype

def source (Γ : Grammar T N) (e : Slot Γ) : Vertex Γ := ⟨_,Or.inr (Or.inl ⟨e.1,rfl⟩)⟩
def target (Γ : Grammar T N) (e : Slot Γ) : Vertex Γ := ⟨_,Or.inr (Or.inr ⟨e,rfl⟩)⟩

noncomputable def label {Γ : Grammar T N} (wn : Γ.WellNested) (ev : T→G) (k : ℕ) (e : Slot Γ) : Linear G (Fin k) :=
  layerSubstitution wn e.1.val.val e.1.val.property e.2.val e.2.isLt e.1.property.choose ev k

theorem arity_bound (Γ : Grammar T N) : ∃k,∀v : Vertex Γ,Γ.arity v.val≤k := by
  classical
  let _ := Fintype.ofFinite (Vertex Γ)
  exact ⟨Finset.univ.sup (fun v : Vertex Γ => Γ.arity v.val),fun v => Finset.le_sup (f:=fun v : Vertex Γ => Γ.arity v.val) (Finset.mem_univ v)⟩

theorem path_lifts {Γ : Grammar T N} (wn : Γ.WellNested) (ev : T→G) (k : ℕ)
    (bound : ∀v : Vertex Γ,Γ.arity v.val≤k) {u v : Vertex Γ} {a : Linear G (Fin k)}
    (path : Graph.Path (source Γ) (target Γ) (label wn ev k) u v a) (w : Tuple T) (ok : Γ.Derives v.val w) :
    ∃z : Tuple T,Γ.Derives u.val z ∧ ∀i : Fin k,(a.row i).value (values ev k w)=values ev k z i := by
  induction path generalizing w with
  | empty u =>
    refine ⟨w,ok,?_⟩
    intro i
    change 1*values ev k w i*1=_
    simp
  | step e tail ih =>
    obtain ⟨y,dy,act⟩ := ih w ok
    obtain ⟨z,dz,hz⟩ := step_lifts wn e.1.val.val e.1.val.property e.2 e.2.isLt e.1.property.choose
      e.1.property.choose_spec ev k y dy (bound (target Γ e))
    refine ⟨z,dz,?_⟩
    intro i
    change (Raw.substitute _ ((label wn ev k e).row i)).value (values ev k w)=_
    rw [Raw.value_substitute,funext act]
    exact hz i

#print axioms path_lifts
end WellNestedWordProblem.PathCoefficients.Branch
