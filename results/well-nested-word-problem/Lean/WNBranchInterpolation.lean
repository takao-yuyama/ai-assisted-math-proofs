import WNBranchEquations
import WNPathForestInterpolation

/-! The interpolation theorem specialized to productive rules of an actual
well-nested grammar. The same finite reference set and parameter pool work
for all red spines. Separate choices recover the original coefficients. -/
namespace WellNestedWordProblem.PathCoefficients.Families
open WellNestedWordProblem.PathShape WellNestedWordProblem.PathEquations
open TreeAdjoiningLanguages.MonoidWordMarking (Marking)
open MullerSchupp.GrammarDifferences (read)
attribute [local instance] WNPlane.projectInstance
variable {G T N I E V U : Type} [Group G]

theorem plain_interpolation [Finite I] [Finite E] [Finite V] (src dst : E→V) (edge : E→Linear G I)
    (tf : WNPlane.TorsionFiniteWP) {ev : T→G} (m : Marking ev)
    (wp : WellNestedMCFG.IsWellNestedMCFL {w | read ev w=1}) :
    ∃d : Stage G I, ∀u v a,Graph.Path src dst edge u v a → d.Supports src dst edge u v a := by
  have select_ : CanSelect (fun _ : Block G => True) := by
    intro K _ D _; exact ⟨⊤,inferInstance,fun {_} => trivial⟩
  obtain ⟨d,_,all⟩ := graph_interpolation src dst edge tf m wp _ select_
  exact ⟨d,all⟩

theorem red_interpolation {Γ : WellNestedMCFG.Grammar T N} (wn : Γ.WellNested) (terminal : T→G)
    (tf : WNPlane.TorsionFiniteWP) {ev : U→G} (m : Marking ev)
    (wp : WellNestedMCFG.IsWellNestedMCFL {w | read ev w=1})
    (Good : Block G→Prop) (select_ : CanSelect Good) :
    ∃k : ℕ,∃d : Stage G (Fin k),(∀b∈d.pool,Good b) ∧
    ∀ (u v : Branch.Vertex Γ) (a : Linear G (Fin k)),
      Graph.Path (Branch.source Γ) (Branch.target Γ) (Branch.label wn terminal k) u v a →
      ∃F : Family G (Gaps a.shape.slots), (∃h,F.value h=a.coeff) ∧
      Linear.fromTuple a.shape (F.value F.params.origin)∈d.refs ∧ F.variablePool⊆d.pool ∧
      ∀h x,x∈Closure (Branch.yields Γ terminal k v.val) →
        (fun i => ((Linear.fromTuple a.shape (F.value h)).row i).value x)∈Closure (Branch.yields Γ terminal k u.val) := by
  obtain ⟨k,bound⟩ := Branch.arity_bound Γ
  obtain ⟨d,good,all⟩ := graph_interpolation (Branch.source Γ) (Branch.target Γ) (Branch.label wn terminal k)
    tf m wp Good select_
  refine ⟨k,d,good,?_⟩
  intro u v a path
  obtain ⟨y,eq,F,closed,⟨h,real⟩,base,blocks⟩ := d.typed _ _ _ (all u v a path) rfl
  have coeff : y=a.coeff := fromTuple_injective a.shape (eq.trans (Linear.reconstruct a).symm)
  exact ⟨F,⟨h,real.trans coeff⟩,base,blocks,fun h x hx =>
    Branch.red_closure wn terminal k bound u v a.shape (closed h) hx⟩

#print axioms plain_interpolation
#print axioms red_interpolation
end WellNestedWordProblem.PathCoefficients.Families
