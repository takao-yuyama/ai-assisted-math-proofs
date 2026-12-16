import WellNestedWordProblem.CubicalGeometry.AmbientChamberPartition

/-! The contraction is a tree around any chamber root.
Changing the depth function does not change the lifted edges,
the reached sets, or the resulting ambient chamber graph. -/
namespace WellNestedWordProblem.CubicalGeometry.SquarePaths

open SimpleGraph
noncomputable section

variable {V U : Type} {B : Graded V}

private theorem contained_tree_transfer {r r' n n' : (V×U)→(V×U)→Prop}
    (rEq : r=r') (nEq : n=n') (back : ∀ {x y},n x y → n y x) (back' : ∀ {x y},n' x y → n' y x)
    (o : V×U) (tree : (containedSheetGraph r n (fun {_ _}=>back) (reachedSites n o)).IsTree) :
    (containedSheetGraph r' n' (fun {_ _}=>back') (reachedSites n' o)).IsTree := by
  cases rEq
  cases nEq
  exact tree

theorem recentered_gluing_chamber_tree (P : PartialChamberSheets B U) (fresh : V→V→U→U→Prop)
    (inverse : ∀ {x y},B.edge x y → ∀ s t,fresh x y s t ↔ fresh y x t s)
    (unique : ∀ {x y},B.edge x y → ∀ {s t t'},fresh x y s t → fresh x y s t' → t=t')
    (separate : ∀ {x y},B.edge x y → ∀ {s t t'},P.edge x y s t → fresh x y s t' → False)
    (noncrossing : ∀ {x y z w},B.edge x y → B.edge y w → B.edge x z → B.edge z w →
      y≠z → x≠w → ∀ {s t u},fresh x y s t → fresh x z s u → False)
    (mixed : ∀ {x y z w},B.edge x y → B.edge y w → B.edge x z → B.edge z w →
      y≠z → x≠w → ∀ {s t u},P.edge x y s t → fresh x z s u →
        ∃ v,fresh y w t v ∧ P.edge z w u v)
    (centered : ∀ x : V,∃ D : Graded V,D.edge=B.edge ∧ D.level x=0) (o : V×U) :
    let T := P.addColor fresh (fun {_ _}=>inverse) (fun {_ _}=>unique)
      (fun {_ _} d {_ _ _}=>separate d) (fun {_ _ _ _} a b c d p q {_ _ _}=>noncrossing a b c d p q)
      (fun {_ _ _ _} a b c d p q {_ _ _}=>mixed a b c d p q)
    (containedSheetGraph P.liftedEdge T.liftedEdge (fun {_ _}=>T.lifted_edge_symm)
      (reachedSites T.liftedEdge o)).IsTree := by
  intro T
  obtain ⟨B',edges,root⟩ := centered o.1
  let P' := P.regrade B' edges
  let T' := P'.addColor fresh (fun {_ _} e=>inverse (edges ▸ e)) (fun {_ _} e=>unique (edges ▸ e))
    (fun {_ _} e {_ _ _}=>separate (edges ▸ e))
    (fun {_ _ _ _} a b c d p q {_ _ _}=>noncrossing (edges ▸ a) (edges ▸ b) (edges ▸ c) (edges ▸ d) p q)
    (fun {_ _ _ _} a b c d p q {_ _ _}=>mixed (edges ▸ a) (edges ▸ b) (edges ▸ c) (edges ▸ d) p q)
  have centres' (x : V) : ∃ D : Graded V,D.edge=B'.edge ∧ D.level x=0 := by
    obtain ⟨D,h,r⟩ := centered x
    exact ⟨D,h.trans edges.symm,r⟩
  have tree := one_color_glued_chamber_tree P' fresh (fun {_ _} e=>inverse (edges ▸ e))
    (fun {_ _} e=>unique (edges ▸ e)) (fun {_ _} e {_ _ _}=>separate (edges ▸ e))
    (fun {_ _ _ _} a b c d p q {_ _ _}=>noncrossing (edges ▸ a) (edges ▸ b) (edges ▸ c) (edges ▸ d) p q)
    (fun {_ _ _ _} a b c d p q {_ _ _}=>mixed (edges ▸ a) (edges ▸ b) (edges ▸ c) (edges ▸ d) p q)
    centres' o root
  have contained :=
    (ambientChamberPartitionIso P' T' (fun {_ _} h=>⟨h.1,.inl h.2⟩) o root).isTree_iff.mp tree
  have oldEq : P'.liftedEdge=P.liftedEdge := P.lifted_edge_regrade B' edges
  have newEq : T'.liftedEdge=T.liftedEdge := by
    funext x y
    apply propext
    change (B'.edge x.1 y.1 ∧ (P.edge x.1 y.1 x.2 y.2 ∨ fresh x.1 y.1 x.2 y.2)) ↔
      (B.edge x.1 y.1 ∧ (P.edge x.1 y.1 x.2 y.2 ∨ fresh x.1 y.1 x.2 y.2))
    rw [edges]
  exact contained_tree_transfer oldEq newEq (fun {_ _}=>T'.lifted_edge_symm)
    (fun {_ _}=>T.lifted_edge_symm) o contained

end
end WellNestedWordProblem.CubicalGeometry.SquarePaths

#print axioms WellNestedWordProblem.CubicalGeometry.SquarePaths.recentered_gluing_chamber_tree
