import WNGrammarRedSpinePaths
import WNBranchBlueInterpolation

namespace WellNestedWordProblem.OrderedBranch.TwoRows
open WellNestedMCFG WellNestedWordProblem.PathCoefficients WellNestedWordProblem.PathCoefficients.Families WellNestedWordProblem.PathEquations
open TreeAdjoiningLanguages.MonoidWordMarking (Marking)
open MullerSchupp.GrammarDifferences (read)
attribute [local instance] WNPlane.projectInstance
variable {T N G U:Type} [Group G]

theorem red_family {Γ:Grammar T N} (wn:Γ.WellNested) (terminal:T→G) (tf:WNPlane.TorsionFiniteWP)
    {ev:U→G} (m:Marking ev) (wp:IsWellNestedMCFL {w | read ev w=1}) (Good:Block G→Prop) (select_:CanSelect Good) :
    ∃k:ℕ,∃R:Set (Fin k→G),∃P:Set (Block G),R.Finite ∧ P.Finite ∧ (∀b∈P,Good b) ∧
      ∀a r,Spine Γ a r → Γ.arity a≤k ∧ ∃F:Family G (Fin k),
        (∀h,F.value h∈Closure (Branch.yields Γ terminal k a)) ∧
        (∃h,F.value h=Branch.values terminal k r) ∧ F.value F.params.origin∈R ∧ F.variablePool⊆P := by
  classical
  obtain ⟨k,bound⟩ := Branch.arity_bound Γ
  obtain ⟨D,good,run⟩ := graph_interpolation (Branch.source Γ) (Branch.target Γ) (Branch.label wn terminal k)
    tf m wp Good select_
  let bas (q:Branch.Productive Γ) := Branch.values terminal k (bottom q)
  let R := (fun p => Blue.applyTuple p.1 p.2) '' ((Set.range bas) ×ˢ D.refs)
  have fin : R.Finite := ((Set.finite_range bas).prod D.finiteRefs).image _
  refine ⟨k,R,D.pool,fin,D.finitePool,good,?_⟩
  intro a r sp
  let head:Branch.Vertex Γ := ⟨a,sp.named⟩
  obtain ⟨q,L,path,real⟩ := spine_path wn terminal k bound sp
  obtain ⟨c,byShape,F,closed,⟨h,restore⟩,base,blocks⟩ := D.typed _ _ _ (run _ _ _ path) rfl
  let value := Blue.family (bas q) L.shape F
  refine ⟨bound head,value,fun z => ?_,⟨h,?_⟩,?_,blocks⟩
  · have bd : Γ.Derives (node q).val (bottom q) := (Spine.base q).derives
    exact Branch.red_closure wn terminal k bound head (node q) _ (closed z)
      (subset_closure _ ⟨bottom q,bd,rfl⟩)
  · change Blue.applyTuple (bas q) (Linear.fromTuple L.shape (F.value h))=_
    rw [restore,byShape]; exact funext real
  · exact ⟨(bas q,Linear.fromTuple L.shape (F.value F.params.origin)),⟨⟨q,rfl⟩,base⟩,rfl⟩

#print axioms red_family
end WellNestedWordProblem.OrderedBranch.TwoRows
