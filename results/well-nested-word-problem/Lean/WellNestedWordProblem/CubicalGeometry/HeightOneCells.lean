import WellNestedWordProblem.CubicalGeometry.HeightOneNormalizers

namespace WellNestedWordProblem.CubicalGeometry.Depth
open MullerSchupp.GroupComparisons (GroupLaw)
open scoped Pointwise
attribute [local instance] WellNestedWordProblem.Geometry.Electric.Combing.toGroup
variable {G I:Type} [GroupLaw G] [Fintype I] {H:I→Subgroup G} [DecidableEq (Coset H)]

omit [Fintype I] in
theorem height_one_apart (F:Family H) (one:F.depth=1) (i j:I) (different:i≠j) (g:G) :
    Finite (H i⊓(H j).map (MulAut.conj g).toMonoidHom:Subgroup G) := by
  classical
  by_contra! live
  let u (k:I):=representative H k 1
  have same (k:I):setwise G {u k}=H k := by
    ext a
    change a • ({u k}:Finset (Coset H))={u k} ↔ _
    simp [u,fixes_rep]
  have overlap:Infinite (setwise G {u i}⊓(setwise G {u j}).map (MulAut.conj g).toMonoidHom:Subgroup G) := by
    rwa [same,same]
  have singleton (k:I):({u k}:Finset _).card=F.depth := (Finset.card_singleton _).trans one.symm
  have eq:=deepest_malnormal G F.height (singleton i) (singleton j) g overlap
  have labels:g • u j=u i:=by simpa using eq
  exact different (congrArg Coset.label labels).symm

end WellNestedWordProblem.CubicalGeometry.Depth

namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter
open WellNestedWordProblem.CubicalGeometry.Depth Classical
open MullerSchupp.GroupComparisons (GroupLaw)
attribute [local instance] Electric.Combing.toGroup
variable {G:Type} [GroupLaw G] {seeds:List (Set G)}

theorem singleton_good {v:Orientation seeds} (reach:(dualGraph seeds).Reachable (principal seeds 1) v) :
    Good {v} := by
  classical
  refine ⟨⟨v,by simp,∅,by simp,?_,?_⟩,by simpa using reach⟩
  · intro S sub
    have e:S=∅:=Finset.subset_empty.mp sub
    exact ⟨v,by simp,by simp [e,flipChoice]⟩
  · intro u hu
    have e:u=v:=by simpa using hu
    exact ⟨∅,by simp,by simp [e,flipChoice]⟩

/-- At height one, every cell with more than one vertex in the
original complex already has finite setwise stabilizer. -/
theorem height_one_positive_cells (L:LocalFamily seeds) (F:Family (fun r:L.cells=>pointGroup r.val))
    (one:F.depth=1) (c:Finset (Orientation seeds)) (hc:Good c) (big:1<c.card) :
    Finite (stabilizer c) := by
  classical
  have reps (r:L.cells) (notSingle:1<r.val.card):Finite (stabilizer r.val) := by
    obtain ⟨v,hv⟩:=Finset.card_pos.mp (by omega : 0<r.val.card)
    obtain ⟨x,mem⟩:=L.cover {v} (singleton_good ((L.good r.val r.property).2 v hv))
    let s:L.cells:=⟨_,mem⟩
    have sone:s.val.card=1:=by simp [s]
    have ne:r≠s:=fun eq=>by rw [eq,sone] at notSingle; omega
    have _:=height_one_apart F one r s ne x⁻¹
    have into:pointGroup r.val≤(pointGroup s.val).map (MulAut.conj x⁻¹).toMonoidHom := by
      intro z hz
      have val:MulAut.conj x z∈pointGroup s.val := by
        apply mem_pointGroup.mpr
        intro u hu
        have ue:u=translateChoice x v:=by simpa [s] using hu
        rw [ue]
        have fixed:=mem_pointGroup.mp hz v hv
        simpa [MulAut.conj_apply,translateChoice_mul,mul_assoc] using congrArg (translateChoice x) fixed
      exact ⟨_,val,by simp [MulAut.conj_apply,mul_assoc]⟩
    let incl:=Subgroup.inclusion (le_inf (le_refl (pointGroup r.val)) into)
    let _:=Finite.of_injective incl (Subgroup.inclusion_injective _)
    let D:=(pointGroup r.val).subgroupOf (stabilizer r.val)
    have fin:Finite D:=Finite.of_injective (fun a:D=>(⟨a.val.val,a.property⟩:pointGroup r.val))
      (fun a b eq=>Subtype.ext (Subtype.ext (congrArg (fun p:pointGroup r.val=>p.val) eq)))
    exact (Subgroup.finite_iff_finite_and_finiteIndex D).mpr ⟨fin,point_index _⟩
  obtain ⟨y,mem⟩:=L.cover c hc
  let r:L.cells:=⟨_,mem⟩
  have size:r.val.card=c.card:=Finset.card_image_of_injective _ (fun a b eq=>by
    simpa [translateChoice_mul] using congrArg (translateChoice y⁻¹) eq)
  have _:=reps r (size ▸ big)
  let incl (a:stabilizer c):stabilizer r.val:=⟨y*a.val*y⁻¹,translate_stabilizer y a.property⟩
  exact Finite.of_injective incl (fun a b eq=>Subtype.ext ((MulAut.conj y).injective (congrArg Subtype.val eq)))

end WellNestedWordProblem.Geometry.Walls.CubicalCenter
#print axioms WellNestedWordProblem.Geometry.Walls.CubicalCenter.height_one_positive_cells
