import WNGeometryRipsSeparator
import WNGeometryBoundedDiameter
import WNGeometryLocalQuasiconvexity
import WNGeometrySubgroupIntersection
import WNGeometryWallLocalFiniteness

/-! Concrete stabilizers of the complementary sides are quasiconvex.
This includes the stabilizers of unordered walls, which have a finite
right-coset cover by the side stabilizers. -/
namespace WellNestedWordProblem.Geometry.Walls
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.Relative WellNestedWordProblem.Geometry.Electric WellNestedWordProblem.Geometry.Itineraries WellNestedWordProblem.Geometry.Layers
attribute [local instance] Electric.Combing.toGroup
variable {G T:Type} [GroupLaw G] {ev:T→G}

def sideGroup (H:Subgroup G) (U:Set G) : Subgroup G where
  carrier := SideStabilizer (·∈H) U
  one_mem' := ⟨H.one_mem,fun x=>by change U (1*x) ↔ U x; simp⟩
  mul_mem' := by
    rintro g h ⟨hg,gs⟩ ⟨hh,hs⟩
    refine ⟨H.mul_mem hg hh,?_⟩
    intro v; change U ((g*h)*v)↔U v; rw [mul_assoc]; exact (gs _).trans (hs _)
  inv_mem' := by
    rintro g ⟨hg,gs⟩
    refine ⟨H.inv_mem hg,?_⟩
    intro v
    have e := gs (g⁻¹*v)
    change U (g*(g⁻¹*v))↔U (g⁻¹*v) at e
    change U (g⁻¹*v)↔U v
    simpa using e.symm

def wallGroup (U:Set G) : Subgroup G where
  carrier := WallStabilizer U
  one_mem' := (wall_stabilizer_subgroup U).unit
  mul_mem' := (wall_stabilizer_subgroup U).mult
  inv_mem' := (wall_stabilizer_subgroup U).inverse

theorem mathlib_fg (H:Subgroup G) (gen:MullerSchupp.PathGrowth.FinitelyGenerated (·∈H)) : H.FG := by
  classical
  obtain ⟨xs,iff⟩ := gen
  refine ⟨xs.toFinset,?_⟩
  ext x
  have eq : x∈H ↔ MullerSchupp.PathGrowth.Span xs x := iff x
  rw [eq]
  clear eq
  constructor
  · intro hx
    induction hx using Subgroup.closure_induction with
    | mem x h => exact .gen (by simpa using h)
    | one => exact .unit
    | mul x y _ _ a b => exact .mult a b
    | inv x _ a => exact .inv a
  · intro hx
    induction hx with
    | unit => exact Subgroup.one_mem _
    | gen h => exact Subgroup.subset_closure (by simpa using h)
    | mult _ _ a b => exact Subgroup.mul_mem _ a b
    | inv _ a => exact Subgroup.inv_mem _ a

theorem full_stabilizer (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
    (H:Subgroup G) {Q:Nat} (qc:IsQuasiconvex m H Q) (fre:FreeSub H)
    (U:Set G) (gen:MullerSchupp.PathGrowth.FinitelyGenerated (SideStabilizer (·∈H) U))
    (cover:∃rs:List G,∀g,WallStabilizer U g → ∃k,SideStabilizer (·∈H) U k ∧ ∃r∈rs,g=k*r) :
    (∃R,IsQuasiconvex m (wallGroup U) R) ∧ FreeSub (wallGroup U) := by
  classical
  let K := sideGroup H U
  let W := wallGroup U
  have kh : K≤H := fun _ h=>h.1
  have kw : K≤W := fun _ h=>side_in_wall h
  obtain ⟨D,conv⟩ := subgroup_quasiconvex m H K qc fre kh (mathlib_fg K gen)
  obtain ⟨rs,cover⟩ := cover
  let R := (rs.map m.norm.len).sum
  have near (g:G) (hg:g∈W) : ∃k∈K,(wordDistance m).d g k≤R := by
    obtain ⟨k,hk,r,hr,e⟩ := cover g hg
    refine ⟨k,hk,?_⟩
    rw [(wordDistance m).symm,e]
    change m.norm.len (k⁻¹*(k*r))≤R
    rw [inv_mul_cancel_left]
    exact List.single_le_sum (fun x _=>Nat.zero_le x) _ (List.mem_map_of_mem hr)
  have result := hausdorff (OrdinaryHyperbolicity.geodesic m) C hyp (K:Set G) (W:Set G) D R conv near
    (fun k hk=>⟨k,kw hk,by rw [(wordDistance m).refl]; omega⟩)
  refine ⟨⟨_,result⟩,?_⟩
  let L := K.subgroupOf W
  let reps := rs.filterMap (fun r=> if h:r∈W then some (⟨r,h⟩:W) else none)
  have _ : L.FiniteIndex := index_of_right_cover L reps (by
    intro g
    obtain ⟨k,hk,r,hr,e⟩ := cover g.val g.property
    have rw' : k⁻¹*g.val=r := by rw [e]; group
    have mem : r∈W := rw' ▸ W.mul_mem (W.inv_mem (kw hk)) g.property
    refine ⟨⟨r,mem⟩,List.mem_filterMap.mpr ⟨r,hr,by simp [mem]⟩,?_⟩
    change g.val*r⁻¹∈K
    have inK : k∈K := hk
    simpa [e] using inK)
  have fk : FreeSub K := free_under_embedding (Subgroup.inclusion kh) (Subgroup.inclusion_injective kh) fre
  exact finite_index_intersection K W fk

#print axioms full_stabilizer
end WellNestedWordProblem.Geometry.Walls
