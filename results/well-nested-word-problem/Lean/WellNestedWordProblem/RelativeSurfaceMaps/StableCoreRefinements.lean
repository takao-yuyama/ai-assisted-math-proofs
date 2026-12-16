import WellNestedWordProblem.RelativeSurfaceMaps.BoundedCoreSubgroups
import WellNestedWordProblem.RelativeSurfaceMaps.FiniteCorePruning
namespace WellNestedWordProblem.RelativeSurfaceMaps.Refinement
open MullerSchupp.GroupTree WNPlane.FreeFactors WellNestedWordProblem.RelativeSurfaceMaps.GraphRoutes WellNestedWordProblem.GraphPair.Whitehead
attribute [local instance] WNPlane.projectInstance
variable {D B:Type} [DecidableEq B] [Finite B]

/-- Once an increasing family of marked axis types has bounded cardinality,
all later refinements use the same finite set of types. -/
theorem stable_support (s:ℕ→Finset D) (m:ℕ) (increase:∀i,s i⊆s (i+1))
    (bound:∀i,(s i).card ≤ m):∃k,∀j,s (k+j)=s k:=by
  classical
  let realized (n:ℕ):Prop:=∃i,m-(s i).card=n
  have some_:∃n,realized n:=⟨_,0,rfl⟩
  obtain ⟨k,eq⟩:=Nat.find_spec some_
  refine ⟨k,fun j=>?_⟩
  have minimal:=Nat.find_min' some_ (show realized (m-(s (k+j)).card) from ⟨_,rfl⟩)
  have sub:s k⊆s (k+j):=by
    clear minimal
    induction j with
    | zero=>exact Finset.Subset.refl _
    | succ j ih=>exact ih.trans (increase _)
  have small: (s (k+j)).card≤(s k).card:=by
    have:=bound (k+j);have:=bound k;omega
  exact (Finset.eq_of_subset_of_card_le sub small).symm

/-- On a tail with fixed support, bounded core volume for each lost
stabilizer rules out an infinite sequence of genuine refinements.
The short generating set is obtained from the edges in its actual
finite Schreier model. -/
theorem no_stable_core_chain (support:ℕ→Finset D) (m:ℕ)
    (increase:∀i,support i⊆support (i+1)) (cardBound:∀i,(support i).card ≤ m)
    (W:ℕ→Type) (s:∀i,Rooted (W i)) (a:∀i,Action (FreeGroup B) (W i) (s i))
    (drops:∀i H,Elliptic (a (i+1)) H→Elliptic (a i) H)
    (cores:∀k,(∀j,support (k+j)=support k)→∃N,∀j,
      ∃(v:W (k+j))(M:CoreModel (Fix (a (k+j)) v)),
        ¬Elliptic (a (k+j+1)) (Fix (a (k+j)) v) ∧ Nat.card M.V≤N):False:=by
  classical
  obtain ⟨k,stable⟩:=stable_support support m increase cardBound
  obtain ⟨N,lost⟩:=cores k stable
  let ball:Finset (FreeGroup B):=(BoundaryCut.norm_ball (B:=B) (2*N)).toFinset
  apply no_bounded_chain ball (fun j=>W (k+j)) (fun j=>s (k+j)) (fun j=>a (k+j)) (fun j=>drops (k+j))
  intro j
  obtain ⟨v,M,gone,small⟩:=lost j
  obtain ⟨S,hS,gen⟩:=small_generators M.tree M.label N small
  refine ⟨v,gone,M.offset,S,?_,?_⟩
  · intro g h
    apply (Set.Finite.mem_toFinset _).mpr
    have:=hS g h
    change FreeGroup.norm g≤2*N
    omega
  · rw [gen,M.image]

#print axioms stable_support
#print axioms no_stable_core_chain
end WellNestedWordProblem.RelativeSurfaceMaps.Refinement
