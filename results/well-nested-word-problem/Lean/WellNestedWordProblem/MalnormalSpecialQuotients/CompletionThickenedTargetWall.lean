import WellNestedWordProblem.MalnormalSpecialQuotients.CompletionPreimageOrbits
import WellNestedWordProblem.MalnormalSpecialQuotients.ArtinSuperconvexHull
import WellNestedWordProblem.MalnormalSpecialQuotients.DevelopedOrbitHullModel

/-! A carrier at bounded distance from a quasiconvex subgroup has
a quasiconvex, cocompact convex thickening in a hyperbolic local
development. The radius of the prescribed thickening is arbitrary. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.Canonical

open WellNestedWordProblem.MalnormalSpecialQuotients.ArtinWords WellNestedWordProblem.MalnormalSpecialQuotients.Development WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore
open WellNestedWordProblem.Geometry.Quasiconvex
noncomputable section

variable {L V : Type} [Finite V] [Fintype L] {E : L→L→Prop}
variable (X : Local E V) (o : V)
local instance instMulActionSubtypeArtinMemSubgroupLoops_wNMSQTCompletionThickenedTargetWall : MulAction (loops X o) (Artin E) where
  smul h g := h.val*g
  one_smul g := one_mul g
  mul_smul h k g := mul_assoc h.val k.val g

omit [Finite V] in
theorem thickened_target_wall_has_convex_orbit_bank
    (H : Subgroup (Artin E)) (inc : H≤loops X o)
    (C Q R M : ℕ) (hyp : Rips.FourPoint (metric X o) C)
    (qc : SetConvex (metric X o) (ArtinHull.orbitSites X o H) Q)
    (D : Set (Artin E)) (near : ∀ d∈D, ∃ h∈H, dist E d h≤R) :
    ∃ T : Set (Artin E), T⊆sites X o ∧ 1∈T ∧ ArtinHull.Convex T ∧
      HasOrbitBank (H.comap (loops X o).subtype) T ∧
      ∀ u∈sites X o, ∀ v∈D, dist E u v≤M → u∈T := by
  let K := H.comap (loops X o).subtype
  let Q' := Q+R+M
  let T := ArtinHull.carrier X o H (Q'+4*C)
  have widened : SetConvex (metric X o) (ArtinHull.orbitSites X o H) Q' := by
    intro p x y i hi
    obtain ⟨z,inH,close⟩ := qc p x y i hi
    exact ⟨z,inH,close.trans (by dsimp [Q']; omega)⟩
  obtain ⟨_,stable,cv,base,B,bound⟩ := ArtinHull.main_hull X o H inc C Q' hyp widened
  refine ⟨T,fun _ h => h.1,base,cv,?_,?_⟩
  · let I := {x : Artin E // x∈T ∧ dist E x 1≤B}
    have finite : Finite I := by
      let q : sites X o := ⟨1,o,.nil o⟩
      let map_ (x : I) : {y : sites X o | (metric X o).d y q≤B} :=
        ⟨⟨x.val,x.property.1.1⟩,x.property.2⟩
      let _ : Finite {y : sites X o | (metric X o).d y q≤B} :=
        (ArtinWall.developed_metric_proper X o q B).to_subtype
      exact Finite.of_injective map_ (fun x y eq => Subtype.ext
        (congrArg (fun v : {y : sites X o | (metric X o).d y q≤B} => v.val.val) eq))
    refine ⟨I,finite,Subtype.val,Set.Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨i,k,rfl⟩
      exact stable ⟨k.val.val,k.property⟩ i.val i.property.1
    · intro x mem
      let z : sites X o := ⟨x,mem.1⟩
      obtain ⟨h,inH,atH⟩ := bound z mem
      let v : Artin E := h⁻¹*x
      have inside : v∈T := stable ⟨h⁻¹,H.inv_mem inH⟩ x mem
      have close : dist E v 1≤B := by
        have e := ArtinHull.translate_dist h v 1
        rw [show h*v=x from mul_inv_cancel_left h x,mul_one] at e
        exact e ▸ atH
      refine ⟨⟨v,inside,close⟩,⟨⟨h,inc inH⟩,inH⟩,?_⟩
      exact mul_inv_cancel_left h x
  · intro u inSites v hv around
    obtain ⟨h,inH,nearH⟩ := near v hv
    refine ⟨inSites,ArtinHull.in_hull E _ ?_⟩
    refine ⟨⟨u,inSites⟩,⟨⟨h,o,inc inH⟩,inH,?_⟩,rfl⟩
    change dist E u h≤Q'+4*C
    have tri := (wordMetric E).triangle u v h
    change dist E u h≤dist E u v+dist E v h at tri
    dsimp only [Q']
    omega

end
end WellNestedWordProblem.MalnormalSpecialQuotients.Canonical

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.Canonical.thickened_target_wall_has_convex_orbit_bank
