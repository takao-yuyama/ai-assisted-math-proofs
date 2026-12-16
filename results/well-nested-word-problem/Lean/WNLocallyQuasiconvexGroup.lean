import WNSubgroupMetricBound
import WNQuasiconvexDetours
import WNEndsRaySelection

namespace WellNestedWordProblem.Classification
open WNPlane WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Quasiconvex
open MullerSchupp.CenterGeometry (Marking)
attribute [local instance] WNPlane.projectInstance
variable {G T:Type} [Group G] {ev:T→G}

/-- Every finitely generated subgroup is quasiconvex in the same
ordinary word metric on the ambient group. -/
theorem locally_quasiconvex (m:Marking ev)
    (wp:WellNestedMCFG.IsWellNestedMCFL {w | MullerSchupp.GrammarDifferences.read ev w=1}) (H:Subgroup G) (fg:H.FG) :
    ∃R,SetConvex (wordDistance m) (H:Set G) R := by
  classical
  let _ : Group.FG H := (Group.fg_iff_subgroup_fg H).mpr fg
  obtain ⟨U,v,⟨sm⟩⟩ := fg_marking H
  let small := TreeAdjoiningLanguages.MonoidWordMarking.symmetrize sm
  let b := MullerSchupp.FreeWordProblem.letter v
  obtain ⟨P,bound⟩ := subgroup_undistorted m small H.subtype H.subtype_injective wp
  let L := small.letters.toFinset.sup (fun t=>m.norm.len (b t).val)
  obtain ⟨C,hyp⟩ := (geometric_conclusions m wp).1
  apply quasiconvex_of_linear_paths C L P hyp
  intro x hx y hy
  let h:H := ⟨x,hx⟩
  let k:H := ⟨y,hy⟩
  obtain ⟨a,a0,al,len⟩ := OrdinaryHyperbolicity.geodesic small h k
  refine ⟨fun j=>(a.v j).val,a.n,congrArg Subtype.val a0,congrArg Subtype.val al,?_,
    fun j _=>(a.v j).property,?_⟩
  · have z := bound (h⁻¹*k)
    change small.norm.len ((1:H)⁻¹*(h⁻¹*k)) ≤ P*(m.norm.len ((1:G)⁻¹*(x⁻¹*y))+1) at z
    rw [len]; change small.norm.len (h⁻¹*k) ≤ P*(m.norm.len (x⁻¹*y)+1)
    simpa only [inv_one,one_mul] using z
  · intro j hj
    obtain ⟨t,edge⟩ := WellNestedWordProblem.EndsEssentialTree.unit_edge small (x:=a.v j) (y:=a.v (j+1)) (by
      rw [a.iso j (j+1) (by omega) hj]; omega)
    change a.v (j+1)=a.v j*b t at edge
    change m.norm.len ((a.v j).val⁻¹*(a.v (j+1)).val) ≤ L
    rw [edge,Subgroup.coe_mul,inv_mul_cancel_left]
    exact Finset.le_sup (f:=fun t=>m.norm.len (b t).val) (List.mem_toFinset.mpr (small.all t))

end WellNestedWordProblem.Classification
#print axioms WellNestedWordProblem.Classification.locally_quasiconvex
