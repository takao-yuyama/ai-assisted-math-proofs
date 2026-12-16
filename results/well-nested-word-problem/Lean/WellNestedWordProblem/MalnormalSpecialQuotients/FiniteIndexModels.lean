import WellNestedWordProblem.MalnormalSpecialQuotients.LocalCoverActions

namespace WellNestedWordProblem.MalnormalSpecialQuotients
open WellNestedWordProblem.MalnormalSpecialQuotients.Canonical

private theorem induced_cover {G:Type} [Group G] (H K:Subgroup G) [K.FiniteIndex] (inc:H≤K)
    (r:K→*H) (fix:∀h:H,r (Subgroup.inclusion inc h)=h) (D:Subgroup H) [D.FiniteIndex]:
    ∃J:Subgroup G,J.FiniteIndex ∧ H⊓J=D.map H.subtype:=by
  let C:=D.comap r
  let J:=C.map K.subtype
  let _ : C.FiniteIndex:=inferInstanceAs (D.comap r).FiniteIndex
  have idx:J.FiniteIndex:=⟨by
    rw [show J=C.map K.subtype from rfl,Subgroup.index_map_subtype]
    exact Nat.mul_ne_zero (Subgroup.FiniteIndex.index_ne_zero (H:=C)) (Subgroup.FiniteIndex.index_ne_zero (H:=K))⟩
  refine ⟨J,idx,?_⟩
  ext g
  constructor
  · rintro ⟨hg,k,hk,eq⟩
    let h:H:=⟨g,hg⟩
    have eq':k=Subgroup.inclusion inc h:=Subtype.ext eq
    have yes:r k∈D:=hk
    rw [eq',fix] at yes
    exact ⟨h,yes,rfl⟩
  · rintro ⟨h,hd,rfl⟩
    exact ⟨h.property,Subgroup.inclusion inc h,show r (Subgroup.inclusion inc h)∈D from (fix h).symm ▸ hd,rfl⟩

private theorem coset_stab {G:Type} [Group G] (J:Subgroup G) :
    MulAction.stabilizer G ((1:G):G⧸J)=J:=by
  ext g
  rw [MulAction.mem_stabilizer_iff]
  change ((g*1:G):G⧸J)=↑(1:G) ↔ g∈J
  rw [mul_one,QuotientGroup.eq]
  simp

/-- A based finite cover of a local model can be read in the
finite left-coset action of an Artin subgroup refining a specified
ambient kernel. -/
theorem based_artin_coset_cover {L V : Type} [Finite V] {E : L→L→Prop}
    (X : Local E V) (o : V) (D : Subgroup (loops X o)) [D.FiniteIndex]
    (N : FiniteIndexNormalSubgroup (Artin E))
    (below : D.map (loops X o).subtype≤N.toSubgroup) :
    ∃ J : Subgroup (Artin E), J.FiniteIndex ∧ J≤N.toSubgroup ∧
      loops (actionCover X (Artin E⧸J)) (o,((1 : Artin E) : Artin E⧸J))=D.map (loops X o).subtype := by
  let H := loops X o
  obtain ⟨K,idx,inc,r,fix⟩ := virtual_retract X o
  let _ : K.FiniteIndex := idx
  obtain ⟨J,iJ,cut⟩ := induced_cover H K inc r fix D
  let _ : J.FiniteIndex := iJ
  let J' := J⊓N.toSubgroup
  refine ⟨J',inferInstance,inf_le_right,?_⟩
  rw [action_cover_loops,coset_stab]
  change H⊓(J⊓N.toSubgroup)=D.map H.subtype
  rw [←inf_assoc,cut,inf_eq_left.mpr below]

theorem finite_index_model {G:Type} [Group G] (model:FiniteSpecialModel G) (D:Subgroup G) [D.FiniteIndex]:
    FiniteSpecialModel D:=by
  obtain ⟨L,V,fL,fV,E,sy,irr,X,o,⟨e⟩⟩:=model
  let H:=loops X o
  let D':=D.map e.toMonoidHom
  let _ : D'.FiniteIndex:=Subgroup.FiniteIndex.map_of_surjective D e.surjective
  obtain ⟨K,idx,inc,r,fix⟩:=virtual_retract X o
  obtain ⟨J,fi,cut⟩:=induced_cover H K inc r fix D'
  let V':=V×(Artin E⧸J)
  let o':V':=(o,↑(1:Artin E))
  let Y:=actionCover X (Artin E⧸J)
  have compare:loops Y o'=D'.map H.subtype:=by
    rw [show loops Y o'=H⊓MulAction.stabilizer (Artin E) ((1:Artin E):Artin E⧸J) from action_cover_loops X o _,coset_stab,cut]
  refine ⟨L,V',fL,inferInstance,E,sy,irr,Y,o',?_⟩
  exact ⟨((e.subgroupMap D).trans (D'.equivMapOfInjective H.subtype Subtype.val_injective)).trans
    (MulEquiv.subgroupCongr compare.symm)⟩

theorem virtual_model_subgroup {G:Type} [Group G] (model:VirtualFiniteSpecialModel G)
    (D:Subgroup G) [D.FiniteIndex]:VirtualFiniteSpecialModel D:=by
  obtain ⟨H,idx,M⟩:=model
  let A:=D.subgroupOf H
  let B:=H.subgroupOf D
  let e:A≃*B:={
    toFun x:=⟨⟨x.val.val,x.property⟩,x.val.property⟩
    invFun x:=⟨⟨x.val.val,x.property⟩,x.val.property⟩
    left_inv _:=rfl
    right_inv _:=rfl
    map_mul' _ _:=rfl }
  obtain ⟨L,V,fL,fV,E,sy,ir,X,o,⟨u⟩⟩:=finite_index_model M A
  exact ⟨B,inferInstanceAs (H.subgroupOf D).FiniteIndex,L,V,fL,fV,E,sy,ir,X,o,⟨e.symm.trans u⟩⟩

#print axioms finite_index_model
#print axioms virtual_model_subgroup
end WellNestedWordProblem.MalnormalSpecialQuotients
