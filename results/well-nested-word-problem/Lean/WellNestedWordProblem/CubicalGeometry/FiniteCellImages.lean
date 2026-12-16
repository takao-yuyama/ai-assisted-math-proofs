import WellNestedWordProblem.CubicalGeometry.HeightOneCellImages
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter
open MullerSchupp.GroupComparisons (GroupLaw)
attribute [local instance] Electric.Combing.toGroup
variable {G A:Type} [GroupLaw G] [Group A] {seeds:List (Set G)}

theorem finite_cell_images (L:LocalFamily seeds) (π:G→*A) (finite_:∀i:L.cells,Finite ((pointGroup i.val).map π))
    (c:Finset (Orientation seeds)) (hc:Good c) : Finite ((stabilizer c).map π):=by
  classical
  obtain ⟨x,rep⟩:=L.cover c hc
  let r:L.cells:=⟨_,rep⟩
  let D:=(pointGroup r.val).subgroupOf (stabilizer r.val)
  let φ:=π.subgroupMap (stabilizer r.val)
  have fi:D.FiniteIndex:=point_index _
  have idx:(D.map φ).FiniteIndex:=Subgroup.FiniteIndex.map_of_surjective D (π.subgroupMap_surjective _)
  let embed (z:D.map φ):(pointGroup r.val).map π:=⟨z.val.val,by
    obtain ⟨a,ha,ea⟩:=z.property
    exact ⟨a.val,ha,congrArg Subtype.val ea⟩⟩
  let _:=finite_ r
  have small:Finite (D.map φ):=Finite.of_injective embed (fun a b eq=>Subtype.ext (Subtype.ext (congrArg (fun z:(pointGroup r.val).map π=>z.val) eq)))
  let _ : Finite ((stabilizer r.val).map π):=(Subgroup.finite_iff_finite_and_finiteIndex (D.map φ)).mpr ⟨small,idx⟩
  let emb (z:(stabilizer c).map π):(stabilizer r.val).map π:=⟨MulAut.conj (π x) z.val,by
    obtain ⟨a,ha,eq⟩:=z.property
    exact ⟨_,translate_stabilizer x ha,by simp [MulAut.conj_apply,map_mul,←eq]⟩⟩
  exact Finite.of_injective emb (fun a b eq=>Subtype.ext ((MulAut.conj (π x)).injective (congrArg Subtype.val eq)))

#print axioms finite_cell_images
end WellNestedWordProblem.Geometry.Walls.CubicalCenter
