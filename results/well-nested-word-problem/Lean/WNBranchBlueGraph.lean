import WNBranchBlueExpand
import WNBranchGraph

/-! The exterior values of all genuine holes are exactly the values of
paths in a finite graph, applied to the root exterior tuple. The edges
are labelled once, using one choice of derivable siblings per rule. -/
namespace WellNestedWordProblem.PathCoefficients.Blue
open WellNestedMCFG WellNestedWordProblem.OrderedBranch WellNestedWordProblem.OrderedBranch.Circular
open WellNestedWordProblem.PathCoefficients.Branch (Vertex Slot source target values)
variable {T N G : Type} [Group G]

def origin (Γ : Grammar T N) : Vertex Γ := ⟨Γ.start,Or.inl rfl⟩

noncomputable def label (Γ : Grammar T N) (ev : T→G) (k : ℕ) (e : Slot Γ) : Linear G (Fin k) :=
  let rows := layer e.1.val.val e.2.val e.1.property.choose
  substitution ev k (fun i => rows.getD i []) (List.range (Γ.arity e.1.val.val.head)) List.nodup_range

def rootValue (Γ : Grammar T N) (ev : T→G) (k : ℕ) :=
  values ev k (exterior (root (T:=T) (Γ.arity Γ.start)))

theorem path_realizes {Γ : Grammar T N} (wn : Γ.WellNested) (ev : T→G) (k : ℕ)
    (bound : ∀v : Vertex Γ,Γ.arity v.val≤k) {u v : Vertex Γ} {b : Linear G (Fin k)}
    (path : Graph.Path (target Γ) (source Γ) (label Γ ev k) u v b)
    {O} (ctx : WellNestedWordProblem.OrderedBranch.Branch Γ v.val O) :
    ∃P,WellNestedWordProblem.OrderedBranch.Branch Γ u.val P ∧
      ∀i,(b.row i).value (values ev k (exterior O))=values ev k (exterior P) i := by
  induction path generalizing O with
  | empty v =>
    exact ⟨O,ctx,fun i => by change 1*values ev k (exterior O) i*1=_; simp⟩
  | step e tail ih =>
    obtain ⟨P,sub,run⟩ := ih ctx
    let p := e.1.val.val
    let args := e.1.property.choose
    let I := layer p e.2.val args
    refine ⟨WellNestedWordProblem.OrderedBranch.compose P I,.step sub e.1.val.property e.2.val e.2.isLt args e.1.property.choose_spec,?_⟩
    intro i
    change (Raw.substitute _ ((label Γ ev k e).row i)).value _=_
    rw [Raw.value_substitute,funext run]
    exact one_step_values wn sub I ev k (bound (source Γ e)) i

theorem represents {Γ : Grammar T N} (wn : Γ.WellNested) (ev : T→G)
    (unit : ∀w∈Γ.language,(w.map ev).prod=1) (k : ℕ) (bound : ∀v : Vertex Γ,Γ.arity v.val≤k)
    {n O} (ctx : WellNestedWordProblem.OrderedBranch.Branch Γ n O) :
    ∃ (u : Vertex Γ) (b : Linear G (Fin k)),u.val=n ∧
      Graph.Path (target Γ) (source Γ) (label Γ ev k) u (origin Γ) b ∧
      ∀ i,(b.row i).value (rootValue Γ ev k)=values ev k (exterior O) i := by
  induction ctx with
  | start =>
    exact ⟨origin Γ,1,rfl,.empty _,fun i => by change 1*rootValue Γ ev k i*1=_; simp [rootValue]⟩
  | @step p O ctx rule j hj u yu ih =>
    let pr : WellNestedWordProblem.PathCoefficients.Branch.Productive Γ := ⟨⟨p,rule⟩,⟨u,yu⟩⟩
    let e : Slot Γ := ⟨pr,⟨j,hj⟩⟩
    obtain ⟨v,b,name,path,previous⟩ := ih
    have src : v=source Γ e := Subtype.ext name
    rw [src] at path
    refine ⟨target Γ e,label Γ ev k e*b,rfl,.step e path,?_⟩
    intro i
    change (Raw.substitute _ ((label Γ ev k e).row i)).value _=_
    rw [Raw.value_substitute,funext previous]
    have fixed := fixed_exterior wn rule ctx ev unit j pr.property.choose u pr.property.choose_spec yu k
    exact (one_step_values wn ctx (layer p j pr.property.choose) ev k (bound (source Γ e)) i).trans (congrFun fixed i)

#print axioms path_realizes
#print axioms represents
end WellNestedWordProblem.PathCoefficients.Blue
