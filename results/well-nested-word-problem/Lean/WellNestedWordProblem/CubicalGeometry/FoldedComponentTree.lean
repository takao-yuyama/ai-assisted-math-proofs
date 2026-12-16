import WellNestedWordProblem.CubicalGeometry.SquareFoldedTree

/-! Contracting the connected components of the old edges gives
a tree whenever every square has a parallel pair of old edges. -/
namespace WellNestedWordProblem.CubicalGeometry.SquarePaths

open SimpleGraph
noncomputable section

variable {V : Type}

def contractedSheetGraph (B : SimpleGraph V) (F : SimpleGraph V) : SimpleGraph F.ConnectedComponent where
  Adj x y := x≠y ∧ ∃ u v,B.Adj u v ∧ F.connectedComponentMk u=x ∧ F.connectedComponentMk v=y
  symm := ⟨by
    rintro x y ⟨diff,u,v,adj,first,last⟩
    exact ⟨diff.symm,v,u,adj.symm,last,first⟩⟩
  loopless := ⟨fun _ h=>h.1 rfl⟩

theorem contracted_sheet_graph_is_tree (B : Graded V) (F : SimpleGraph V)
    (under : F≤B.walkGraph) (connected : B.walkGraph.Connected)
    (folds : ∀ {a b c d},B.edge a b → B.edge b d → B.edge a c → B.edge c d →
      b≠c → a≠d → (F.Adj a b ∧ F.Adj c d) ∨ (F.Adj a c ∧ F.Adj b d)) :
    (contractedSheetGraph B.walkGraph F).IsTree := by
  let E := contractedSheetGraph B.walkGraph F
  let q := F.connectedComponentMk
  have onto : Function.Surjective q := by
    intro c
    induction c using Quot.inductionOn with
    | _ x => exact ⟨x,rfl⟩
  have project {x y : V} (walk : B.walkGraph.Walk x y) : E.Reachable (q x) (q y) := by
    induction walk with
    | nil => exact .rfl
    | @cons u v w adj _ later =>
      by_cases equal : q u=q v
      · exact equal.symm ▸ later
      · have edge : E.Adj (q u) (q v) := ⟨equal,u,v,adj,rfl,rfl⟩
        exact edge.reachable.trans later
  have connectedE : E.Connected := by
    rw [connected_iff]
    refine ⟨?_,connected.nonempty.map q⟩
    intro a b
    obtain ⟨u,rfl⟩ := onto a
    obtain ⟨v,rfl⟩ := onto b
    exact project (connected u v).some
  have stay (c : F.ConnectedComponent) : (B.walkGraph.induce {x | q x=c}).Preconnected := by
    let S := {x | q x=c}
    have path {x y : V} (walk : F.Walk x y) (first : x∈S) (last : y∈S) :
        (B.walkGraph.induce S).Reachable ⟨x,first⟩ ⟨y,last⟩ := by
      induction walk with
      | nil => exact .rfl
      | @cons u v w adj _ ih =>
        have eq : q u=q v := ConnectedComponent.connectedComponentMk_eq_of_adj adj
        have vInside : v∈S := by
          change q v=c
          rw [←eq]
          exact first
        have edge : (B.walkGraph.induce S).Adj ⟨u,first⟩ ⟨v,vInside⟩ := under adj
        exact edge.reachable.trans (ih vInside last)
    rintro ⟨x,hx⟩ ⟨y,hy⟩
    have same : F.Reachable x y := ConnectedComponent.eq.mp
      ((show q x=c from hx).trans (show q y=c from hy).symm)
    exact path same.some hx hy
  refine tree_of_folded_squares B E q onto connectedE stay ?_ ?_
  · rintro a b ⟨_,u,v,adj,x,y⟩
    exact ⟨u,v,adj,x,y⟩
  · intro a b c d ab bd ac cd different diag
    have mapOld {u v : V} (h : F.Adj u v) : q u=q v :=
      ConnectedComponent.connectedComponentMk_eq_of_adj h
    exact (folds ab bd ac cd different diag).elim
      (fun ⟨ac,bd⟩=>.inl ⟨mapOld ac,mapOld bd⟩) (fun ⟨ab,cd⟩=>.inr ⟨mapOld ab,mapOld cd⟩)

end
end WellNestedWordProblem.CubicalGeometry.SquarePaths

#print axioms WellNestedWordProblem.CubicalGeometry.SquarePaths.contracted_sheet_graph_is_tree
