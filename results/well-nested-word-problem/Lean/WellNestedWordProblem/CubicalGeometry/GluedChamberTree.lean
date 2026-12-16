import WellNestedWordProblem.CubicalGeometry.FoldedComponentTree
import WellNestedWordProblem.CubicalGeometry.LiftedChamberGrading

/-! A single colour glues old chambers in a tree. In a square
with two old lifts the remaining lifts are old too. With one
fresh lift the mixed square has its two old edges parallel. -/
namespace WellNestedWordProblem.CubicalGeometry.SquarePaths

open Relation SimpleGraph
noncomputable section

variable {V U : Type} {B : Graded V}

def oldEdgesInChamber (P Q : PartialChamberSheets B U) (o : V×U) :
    SimpleGraph {x : V×U // ReflTransGen Q.liftedEdge o x} where
  Adj x y := P.liftedEdge x.val y.val
  symm := ⟨fun _ _=>P.lifted_edge_symm⟩
  loopless := ⟨fun p bad=>(B.walkGraph.loopless.irrefl p.val.1) bad.1⟩

theorem one_color_glued_chamber_tree (P : PartialChamberSheets B U) (fresh : V→V→U→U→Prop)
    (inverse : ∀ {x y},B.edge x y → ∀ s t,fresh x y s t ↔ fresh y x t s)
    (unique : ∀ {x y},B.edge x y → ∀ {s t t'},fresh x y s t → fresh x y s t' → t=t')
    (separate : ∀ {x y},B.edge x y → ∀ {s t t'},P.edge x y s t → fresh x y s t' → False)
    (noncrossing : ∀ {x y z w},B.edge x y → B.edge y w → B.edge x z → B.edge z w →
      y≠z → x≠w → ∀ {s t u},fresh x y s t → fresh x z s u → False)
    (mixed : ∀ {x y z w},B.edge x y → B.edge y w → B.edge x z → B.edge z w →
      y≠z → x≠w → ∀ {s t u},P.edge x y s t → fresh x z s u →
        ∃ v,fresh y w t v ∧ P.edge z w u v)
    (centered : ∀ x : V,∃ D : Graded V,D.edge=B.edge ∧ D.level x=0) (o : V×U) (rooted : B.level o.1=0) :
    let Q := P.addColor fresh (fun {_ _}=>inverse) (fun {_ _}=>unique)
      (fun {_ _} d {_ _ _}=>separate d) (fun {_ _ _ _} a b c d p q {_ _ _}=>noncrossing a b c d p q)
      (fun {_ _ _ _} a b c d p q {_ _ _}=>mixed a b c d p q)
    (contractedSheetGraph (Q.componentGrading o rooted).walkGraph (oldEdgesInChamber P Q o)).IsTree := by
  intro Q
  let L := Q.componentGrading o rooted
  let F := oldEdgesInChamber P Q o
  have oldUnder : F≤L.walkGraph := by
    intro x y old
    change P.liftedEdge x.val y.val at old
    exact ⟨old.1,.inl old.2⟩
  refine contracted_sheet_graph_is_tree L F oldUnder (Q.component_grading_connected o rooted) ?_
  intro a b c d ab bd ac cd distinct diag
  have projection := Q.developed_component_projection_injective centered o
  have bne : b.val.1≠c.val.1 := fun eq=>distinct (projection eq)
  have ane : a.val.1≠d.val.1 := fun eq=>diag (projection eq)
  change Q.liftedEdge a.val b.val at ab
  change Q.liftedEdge a.val c.val at ac
  change Q.liftedEdge b.val d.val at bd
  change Q.liftedEdge c.val d.val at cd
  have left : P.edge a.val.1 b.val.1 a.val.2 b.val.2 ∨ fresh a.val.1 b.val.1 a.val.2 b.val.2 := ab.2
  have right : P.edge a.val.1 c.val.1 a.val.2 c.val.2 ∨ fresh a.val.1 c.val.1 a.val.2 c.val.2 := ac.2
  rcases left with oldL|newL <;> rcases right with oldR|newR
  · obtain ⟨t,fromB,_⟩ := P.square ab.1 bd.1 ac.1 cd.1 bne ane oldL oldR
    have eq := Q.unique bd.1 (.inl fromB) bd.2
    exact Or.inr ⟨⟨ac.1,oldR⟩,⟨bd.1,eq ▸ fromB⟩⟩
  · obtain ⟨t,fromB,fromC⟩ := mixed ab.1 bd.1 ac.1 cd.1 bne ane oldL newR
    have eq := Q.unique bd.1 (.inr fromB) bd.2
    exact Or.inl ⟨⟨ab.1,oldL⟩,⟨cd.1,eq ▸ fromC⟩⟩
  · obtain ⟨t,fromC,fromB⟩ := mixed ac.1 cd.1 ab.1 bd.1 bne.symm ane oldR newL
    have eq := Q.unique cd.1 (.inr fromC) cd.2
    exact Or.inr ⟨⟨ac.1,oldR⟩,⟨bd.1,eq ▸ fromB⟩⟩
  · exact (noncrossing ab.1 bd.1 ac.1 cd.1 bne ane newL newR).elim

end
end WellNestedWordProblem.CubicalGeometry.SquarePaths

#print axioms WellNestedWordProblem.CubicalGeometry.SquarePaths.one_color_glued_chamber_tree
