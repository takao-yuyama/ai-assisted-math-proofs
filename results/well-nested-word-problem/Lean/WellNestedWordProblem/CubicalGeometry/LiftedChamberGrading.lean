import WellNestedWordProblem.CubicalGeometry.ConvexPartialComponents

/-! Restrict the grading to an actual connected lifted chamber.
Descending walks and diamonds stay within the lifted component. -/
namespace WellNestedWordProblem.CubicalGeometry.SquarePaths

open Relation
noncomputable section

variable {V U : Type} {B : Graded V} (P : PartialChamberSheets B U)

def PartialChamberSheets.componentGrading (o : V×U) (start : B.level o.1=0) :
    Graded {x : V×U // ReflTransGen P.liftedEdge o x} where
  edge x y := P.liftedEdge x.val y.val
  symm := fun {_ _}=>P.lifted_edge_symm
  level x := B.level x.val.1
  layers := fun {_ _} edge=>B.layers edge.1
  down := by
    rintro ⟨x,path⟩ stays
    obtain ⟨n,up⟩ := P.up_chain_of_reachable start path
    cases up with
    | empty => exact (stays start).elim
    | step chain edge rise => exact ⟨⟨_,chain.reachable⟩,edge,rise⟩
  diamond := by
    intro y x z xy zy xLevel zLevel distinct
    have apart : x.val.1≠z.val.1 := by
      intro aligned
      have first := P.lifted_edge_symm xy
      have last := P.lifted_edge_symm zy
      have sameSheet : x.val.2=z.val.2 := P.unique first.1 first.2 (aligned.symm ▸ last.2)
      exact distinct (Subtype.ext (Prod.ext aligned sameSheet))
    obtain ⟨v,vx,vz,low⟩ := B.diamond xy.1 zy.1 xLevel zLevel apart
    have diag : y.val.1≠v := by
      intro eq
      change B.level x.val.1+1=B.level y.val.1 at xLevel
      rw [←eq] at low
      omega
    obtain ⟨t,left,right⟩ := P.square (B.symm xy.1) (B.symm vx) (B.symm zy.1) (B.symm vz)
      apart diag (P.lifted_edge_symm xy).2 (P.lifted_edge_symm zy).2
    have xTo : P.liftedEdge x.val (v,t) := ⟨B.symm vx,left⟩
    have zTo : P.liftedEdge z.val (v,t) := ⟨B.symm vz,right⟩
    exact ⟨⟨(v,t),x.property.tail xTo⟩,P.lifted_edge_symm xTo,P.lifted_edge_symm zTo,low⟩

theorem PartialChamberSheets.component_grading_has_unique_root (o : V×U) (start : B.level o.1=0)
    (x : {x : V×U // ReflTransGen P.liftedEdge o x})
    (zero : (P.componentGrading o start).level x=0) : x=⟨o,.refl⟩ := by
  obtain ⟨n,path⟩ := P.up_chain_of_reachable start x.property
  have levels := path.length_at_endpoint
  change B.level x.val.1=0 at zero
  rw [start,zero,zero_add] at levels
  obtain rfl : n=0 := levels
  have empty {v : V×U} (walk : P.UpChain o 0 v) : v=o := by cases walk; rfl
  exact Subtype.ext (empty path)

theorem PartialChamberSheets.component_grading_connected (o : V×U) (start : B.level o.1=0) :
    (P.componentGrading o start).walkGraph.Connected := by
  let S := {x : V×U // ReflTransGen P.liftedEdge o x}
  let base : S := ⟨o,.refl⟩
  have fromBase (x : S) : (P.componentGrading o start).walkGraph.Reachable base x := by
    let go (v : V×U) (p : ReflTransGen P.liftedEdge o v) :
        (P.componentGrading o start).walkGraph.Reachable base (⟨v,p⟩ : S) := by
      induction p with
      | refl => exact .rfl
      | tail p edge ih =>
        exact ih.trans (show (P.componentGrading o start).walkGraph.Adj ⟨_,p⟩ ⟨_,p.tail edge⟩ from edge).reachable
    exact go x.val x.property
  rw [SimpleGraph.connected_iff]
  exact ⟨fun x y=>(fromBase x).symm.trans (fromBase y),⟨base⟩⟩

end
end WellNestedWordProblem.CubicalGeometry.SquarePaths

#print axioms WellNestedWordProblem.CubicalGeometry.SquarePaths.PartialChamberSheets.componentGrading
#print axioms WellNestedWordProblem.CubicalGeometry.SquarePaths.PartialChamberSheets.component_grading_connected
