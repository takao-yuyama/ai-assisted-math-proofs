import WNGeometryQuasiconvexLimitSet
import WNGeometryComponentStabilizer

/-! The actual crossing component of a periodic cut pair has its
stabilizer's limit set as the closure of its endpoints. -/
namespace WellNestedWordProblem.Geometry.RayBoundary
open Set
variable {F Y:Type} [Group F] [TopologicalSpace Y]

theorem component_union (α:F→*Y≃ₜY) (p q:Y):
    ⋃₀ crossingComponent α p q={z | ∃h∈componentGroup α p q,z=α h p ∨ z=α h q}:=by
  have path (k:F):Relation.EqvGen (pairStep α p q) 1 k ↔ k∈componentGroup α p q:=by
    simpa only [inv_one,one_mul] using path_component_group α p q 1 k
  ext z
  constructor
  · rintro ⟨_,⟨k,hk,rfl⟩,⟨u,hu,rfl⟩⟩
    refine ⟨k,(path k).mp hk,?_⟩
    rcases (show u=p ∨ u=q from hu) with rfl|rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro ⟨k,hk,hit⟩
    refine ⟨_,⟨k,(path k).mpr hk,rfl⟩,?_⟩
    rcases hit with rfl|rfl
    · exact Set.mem_image_of_mem _ (by simp)
    · exact Set.mem_image_of_mem _ (by simp)

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
attribute [local instance] Electric.Combing.toGroup
variable {G T:Type} [GroupLaw G] {ev:T→G}
variable (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
local notation "X" => Boundary (wordDistance m) (1:G)
local notation "α" => boundaryAction m C hyp

theorem grammar_component_limit_set
    (wp:WellNestedMCFG.IsWellNestedMCFL {w | MullerSchupp.GrammarDifferences.read ev w=1})
    {g:G} {p q:X} (ne:p≠q) (gi:Function.Injective (fun z:Int=>g^z))
    (gp:Shadows m (repr p) (fun n=>g^n)) (gq:Shadows m (repr q) (fun n=>g⁻¹^n))
    (cut:¬IsPreconnected ({p,q}:Set X)ᶜ) [ConnectedSpace X] [LocallyConnectedSpace X] :
    closure (⋃₀ crossingComponent α p q)=limitSet m (componentGroup α p q):=by
  let H:=componentGroup α p q
  obtain ⟨Q,qc⟩:=grammar_component_quasiconvex m C hyp wp ne gi gp gq cut
  obtain ⟨hE,_⟩:=pole_stabilizer_index m C hyp gi ne gp gq
  have gh:g∈H:=Subgroup.subset_closure (Or.inl hE)
  have back:Function.Injective (fun z:Int=>g⁻¹^z):=by intro i j e; exact gi (by simpa using e)
  rw [component_union]
  exact two_point_limit m C hyp H Q qc ne (pole_in_limit m C hyp H Q qc gh gi gp)
    (pole_in_limit m C hyp H Q qc (H.inv_mem gh) back gq)

#print axioms grammar_component_limit_set
end WellNestedWordProblem.Geometry.RayBoundary
