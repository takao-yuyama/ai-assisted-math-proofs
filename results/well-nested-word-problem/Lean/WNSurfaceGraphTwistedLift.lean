import WNSurfaceGraphTwistedLetters
namespace WellNestedWordProblem.SurfaceGraph.Crosscap
open WellNestedWordProblem.SurfaceGraph.Polygon WellNestedWordProblem.SurfaceGraph.Schreier
variable {X J:Type} (π:FreeGroup X→*Side)

noncomputable def coordinates (W:J→Word X) :
    Occ (fun p:J×Side=>half π p.2 (W p.1)) ≃ (p:Occ (fun j=>paint π 1 (W j)))×Side where
  toFun
    | ⟨(j,q),k⟩=>let i:=(atHalf π q (W j)).symm k; ⟨⟨j,Fin.cast (by simp [paint]) i⟩,q⟩
  invFun
    | ⟨⟨j,i⟩,q⟩=>⟨(j,q),atHalf π q (W j) (Fin.cast (by simp [paint]) i)⟩
  left_inv := by
    rintro ⟨⟨j,q⟩,k⟩
    exact congrArg (fun a:Fin (half π q (W j)).length=>(⟨(j,q),a⟩:Occ (fun p:J×Side=>half π p.2 (W p.1)))) ((atHalf π q (W j)).apply_symm_apply k)
  right_inv := by
    rintro ⟨⟨j,i⟩,q⟩
    simp

theorem half_once (W:J→Word X) (h:Function.Bijective (letterAt (fun j=>paint π 1 (W j)))) :
    Function.Bijective (letterAt (fun p:J×Side=>half π p.2 (W p.1))) := by
  let loc (p:Occ (fun j=>paint π 1 (W j))) := readSheet π (W p.1) (Fin.cast (by simp [paint]) p.2)
  let tail := ((Equiv.sigmaCongrRight (fun p:Occ (fun j=>paint π 1 (W j))=>Equiv.mulLeft (loc p))).trans
    ((Equiv.sigmaEquivProd _ _).trans ((Equiv.prodCongr (Equiv.ofBijective _ h) (Equiv.refl Side)).trans physicalCode)))
  let e:Occ (fun p:J×Side=>half π p.2 (W p.1))≃Lit (Edge Side X) := (coordinates π W).trans tail
  have agree (s:Occ (fun p:J×Side=>half π p.2 (W p.1))) : e s=letterAt _ s := by
    obtain ⟨⟨⟨j,i⟩,q⟩,rfl⟩:=(coordinates π W).symm.surjective s
    change tail ((coordinates π W) ((coordinates π W).symm _))=_
    rw [Equiv.apply_symm_apply]
    exact (half_value π q (W j) (Fin.cast (by simp [paint]) i)).symm
  exact (show (e : _→_)=letterAt _ from funext agree) ▸ e.bijective

theorem after_loop (w:Word X) (even:π (value FreeGroup.of w)=1) (q:Side) : after π q w=q := by simp [after,even]

theorem half_read (t:Tree π) (root:t.tree.root=1) (w:Word X) (even:π (value FreeGroup.of w)=1) (q:Side) :
    ((basis π t root) (value FreeGroup.of (collapse π t (half π q w)))).val=
      path π t q * signed (q==.front) (value FreeGroup.of w) * (path π t q)⁻¹ := by
  have read:=read_collapsed π t root q w
  rw [after_loop π w even] at read
  cases q with
  | front=>exact read
  | rear=>
    have undo (v:Word (Edge Side X)) : value FreeGroup.of (collapse π t (inverted v))=(value FreeGroup.of (collapse π t v))⁻¹ := by
      rw [collapse_value,inverted_value,collapse_value]
    rw [half,undo,map_inv,Subgroup.coe_inv,read]
    simp [signed,mul_assoc]

#print axioms half_once
end WellNestedWordProblem.SurfaceGraph.Crosscap
