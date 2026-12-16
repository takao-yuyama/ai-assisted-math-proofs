import WNSurfaceGraphCoverLaps
namespace WellNestedWordProblem.SurfaceGraph.Schreier
open WellNestedWordProblem.SurfaceGraph.Polygon
variable {J X Q:Type} [Group Q] [Finite Q] (π:FreeGroup X→*Q)

abbrev Occ {J X:Type} (W:J→Word X) := (j:J)×Fin (W j).length
def letterAt (W:J→Word X) (p:Occ W) := (W p.1).get p.2
abbrev Orbit (w:Word X) := Components (π (value FreeGroup.of w))
abbrev Lap (w:Word X) := Fin (orderOf (π (value FreeGroup.of w)))
abbrev Boundary (W:J→Word X) := (j:J)×Orbit π (W j)
noncomputable def lifted (W:J→Word X) (s:Boundary π W) := orbitWord π (W s.1) s.2

noncomputable def offset (w:Word X) (c:Orbit π w) :
    Lap π w × Fin w.length ≃ Fin (orbitWord π w c).length :=
  finProdFinEquiv.trans (finCongr (by rw [orbitWord,walk_length,repeat_length]))

omit [Finite Q] in
theorem offset_val (w:Word X) (c:Orbit π w) (k:Lap π w) (i:Fin w.length) :
    (offset π w c (k,i)).val=k.val*w.length+i.val := by
  change i.val+w.length*k.val=_; simp [Nat.mul_comm,Nat.add_comm]

noncomputable def rearrange (W:J→Word X) :
    Occ (lifted π W) ≃ (p:Occ W) × (Orbit π (W p.1) × Lap π (W p.1)) where
  toFun
    | ⟨⟨j,c⟩,s⟩=>let z:=(offset π (W j) c).symm s; ⟨⟨j,z.2⟩,(c,z.1)⟩
  invFun
    | ⟨⟨j,i⟩,c,k⟩=>⟨⟨j,c⟩,offset π (W j) c (k,i)⟩
  left_inv := by
    rintro ⟨⟨j,c⟩,s⟩
    exact congrArg (fun a:Fin (orbitWord π (W j) c).length=>(⟨⟨j,c⟩,a⟩:Occ (lifted π W))) ((offset π (W j) c).apply_symm_apply s)
  right_inv := by rintro ⟨⟨j,i⟩,c,k⟩; simp

noncomputable def sheetOf (w:Word X) (i:Fin w.length) : (Orbit π w × Lap π w) ≃ Q :=
  (positions _).trans (Equiv.mulLeft
    ((if (w.get i).2 then 1 else π (FreeGroup.of (w.get i).1)) *
       (π (value FreeGroup.of (w.take i.val)))⁻¹))

def labeled : Lit X × Q ≃ Lit (Edge Q X) where
  toFun z := ((z.2,z.1.1),z.1.2)
  invFun u := ((u.1.2,u.2),u.1.1)
  left_inv _ := rfl
  right_inv _ := rfl

theorem get_reindexed (w:Word X) (c:Orbit π w) (k:Lap π w) (i:Fin w.length) :
    (orbitWord π w c).get (offset π w c (k,i))=
      labeled (w.get i,sheetOf π w i (c,k)) := by
  simp only [List.get_eq_getElem,offset_val,orbit_get]
  cases b:(w.get i).2 <;> simp [physical,labeled,sheetOf,after,b,mul_assoc]

/-- Lifting full boundary cycles preserves the property that every edge
of the surface spine occurs exactly once in each orientation. -/
theorem lifted_bijective (W:J→Word X) (h:Function.Bijective (letterAt W)) :
    Function.Bijective (letterAt (lifted π W)) := by
  let tail := ((Equiv.sigmaCongrRight
    (fun p:Occ W=>sheetOf π (W p.1) p.2)).trans ((Equiv.sigmaEquivProd _ _).trans
      ((Equiv.prodCongr (Equiv.ofBijective _ h) (Equiv.refl Q)).trans labeled)))
  let e := (rearrange π W).trans tail
  have agree (s:Occ (lifted π W)) : e s=letterAt (lifted π W) s := by
    obtain ⟨⟨⟨j,i⟩,c,k⟩,rfl⟩ := (rearrange π W).symm.surjective s
    change tail ((rearrange π W) ((rearrange π W).symm _))=_
    rw [Equiv.apply_symm_apply]
    exact (get_reindexed π (W j) c k i).symm
  exact (show (e : _→_)=letterAt (lifted π W) from funext agree) ▸ e.bijective

#print axioms lifted_bijective
end WellNestedWordProblem.SurfaceGraph.Schreier
