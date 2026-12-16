import WellNestedWordProblem.CubicalGeometry.GrammarFillings
open scoped Pointwise

namespace WellNestedWordProblem.CubicalGeometry.Depth
open MullerSchupp.GroupComparisons (GroupLaw)
attribute [local instance] WellNestedWordProblem.Geometry.Electric.Combing.toGroup
variable {G I:Type} [GroupLaw G] [Fintype I] {H:I→Subgroup G} [DecidableEq (Coset H)]

omit [Fintype I] in
theorem height_one_normalizer (F:Family H) (one:F.depth=1) (i:I) [Infinite (H i)] :
    Subgroup.normalizer (H i:Set G)=H i := by
  classical
  let u:=representative H i 1
  have same:setwise G {u}=H i := by
    ext g
    change g • ({u}:Finset (Coset H))={u} ↔ _
    simp [u,fixes_rep]
  apply le_antisymm _ (H i).le_normalizer
  intro g hg
  have norm : (H i).map (MulAut.conj g).toMonoidHom=H i := Subgroup.mem_normalizer_iff_map_conj_eq.mp hg
  have overlap:Infinite (setwise G {u}⊓(setwise G {u}).map (MulAut.conj g).toMonoidHom:Subgroup G) := by
    rw [same,norm,inf_idem]; infer_instance
  have hcard:({u}:Finset _).card=F.depth := (Finset.card_singleton _).trans one.symm
  have fixed:=deepest_malnormal G F.height hcard hcard g overlap
  exact same ▸ (show g∈setwise G {u} from fixed)

end WellNestedWordProblem.CubicalGeometry.Depth

namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter
open WellNestedWordProblem.CubicalGeometry.Depth Classical
open MullerSchupp.GroupComparisons (GroupLaw)
attribute [local instance] Electric.Combing.toGroup
variable {G:Type} [GroupLaw G] {seeds:List (Set G)}

theorem stabilizer_normalizes (c:Finset (Orientation seeds)) :
    stabilizer c ≤ Subgroup.normalizer (pointGroup c:Set G) := by
  intro g hg
  apply Subgroup.mem_normalizer_iff.mpr
  intro a
  constructor
  · intro ha
    apply mem_pointGroup.mpr
    intro v hv
    have inside:=((stabilizer c).inv_mem hg v).mpr hv
    have fixed:=mem_pointGroup.mp ha _ inside
    simpa [translateChoice_mul,mul_assoc] using congrArg (translateChoice g) fixed
  · intro ha
    apply mem_pointGroup.mpr
    intro v hv
    have fixed:=mem_pointGroup.mp ha _ ((hg v).mpr hv)
    simpa [translateChoice_mul] using congrArg (translateChoice g⁻¹) fixed

theorem height_one_stabilizer (L:LocalFamily seeds) (F:Family (fun r:L.cells=>pointGroup r.val))
    (one:F.depth=1) (r:L.cells) [Infinite (pointGroup r.val)] : stabilizer r.val=pointGroup r.val := by
  apply le_antisymm _ (point_le r.val)
  exact (stabilizer_normalizes r.val).trans (height_one_normalizer F one r).le

end WellNestedWordProblem.Geometry.Walls.CubicalCenter
#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.height_one_stabilizer
