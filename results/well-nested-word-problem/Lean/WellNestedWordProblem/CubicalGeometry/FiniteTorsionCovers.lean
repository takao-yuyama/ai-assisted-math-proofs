import WellNestedWordProblem.CubicalGeometry.LongFillings

namespace WellNestedWordProblem.CubicalGeometry.Depth

/-- Every finite list of nonidentity elements can be avoided by a
torsion-free normal subgroup of finite index. -/
def FiniteTorsionCovers (A:Type) [Group A]:Prop :=
  ∀s:Finset A,1∉s → ∃N:FiniteIndexNormalSubgroup A,
    (∀x∈s,x∉N) ∧ ∀x∈N,IsOfFinOrder x → x=1

namespace FiniteTorsionCovers
variable {A B:Type} [Group A] [Group B]

theorem pullback (f:A→*B) (inj:Function.Injective f) (covers:FiniteTorsionCovers B) :
    FiniteTorsionCovers A := by
  classical
  intro s outside
  have miss:1∉s.image f:=by
    rintro h
    obtain ⟨a,ha,eq⟩:=Finset.mem_image.mp h
    exact outside (inj (eq.trans f.map_one.symm) ▸ ha)
  obtain ⟨N,dis,tf⟩:=covers _ miss
  refine ⟨N.comap f,fun x hx mem=>dis _ (Finset.mem_image_of_mem _ hx) mem,?_⟩
  intro x hx tor
  obtain ⟨n,pos,eq⟩:=tor.exists_pow_eq_one
  have image:IsOfFinOrder (f x):=isOfFinOrder_iff_pow_eq_one.mpr ⟨n,pos,by rw [←map_pow,eq,map_one]⟩
  exact inj ((tf _ hx image).trans f.map_one.symm)

/-- A finite extension inherits simultaneous avoidance and absence of
torsion by taking the normal core of a lifted finite-index subgroup. -/
theorem finite_extension (H:Subgroup A) [H.FiniteIndex] (covers:FiniteTorsionCovers H) :
    FiniteTorsionCovers A := by
  classical
  intro s outside
  let local_:=s.subtype (fun x=>x∈H)
  have here (x:H) : x∈local_ ↔ x.val∈s := by simp [local_]
  obtain ⟨N,dis,tf⟩:=covers local_ (fun hit=>outside ((here 1).mp hit))
  let lift_:=N.toSubgroup.map H.subtype
  let _ : lift_.FiniteIndex:=⟨by
    rw [show lift_=N.toSubgroup.map H.subtype from rfl,Subgroup.index_map_subtype]
    exact Nat.mul_ne_zero (Subgroup.FiniteIndex.index_ne_zero (H:=N.toSubgroup))
      (Subgroup.FiniteIndex.index_ne_zero (H:=H))⟩
  refine ⟨FiniteIndexNormalSubgroup.ofSubgroup lift_.normalCore,?_,?_⟩
  · rintro x hx inside
    obtain ⟨v,hv,rfl⟩:=lift_.normalCore_le inside
    exact dis v ((here v).mpr hx) hv
  · intro x hx tor
    obtain ⟨v,hv,rfl⟩:=lift_.normalCore_le hx
    obtain ⟨n,pos,eq⟩:=tor.exists_pow_eq_one
    exact congrArg Subtype.val (tf v hv (isOfFinOrder_iff_pow_eq_one.mpr ⟨n,pos,Subtype.ext eq⟩))

theorem virtually_free (F:Subgroup A) [F.FiniteIndex] [IsFreeGroup F] : FiniteTorsionCovers A := by
  classical
  let _:=WellNestedWordProblem.CubicalGeometry.Schreier.virtually_free_residually_finite F
  obtain ⟨L,tf⟩:=WellNestedWordProblem.Geometry.Walls.CubicalCenter.free_normal F
  intro s outside
  induction s using Finset.induction_on with
  | empty=>exact ⟨L,by simp,tf⟩
  | insert x s fresh ih=>
    obtain ⟨N,miss,free⟩:=ih (fun h=>outside (Finset.mem_insert_of_mem h))
    obtain ⟨M,avoid⟩:=Group.exists_finiteIndexNormalSubgroup_notMem x
      (fun eq=>outside (eq ▸ Finset.mem_insert_self x s))
    refine ⟨M⊓N,?_,fun x hx=>free x hx.2⟩
    rintro y hy hit
    rcases Finset.mem_insert.mp hy with rfl|hs
    · exact avoid hit.1
    · exact miss y hs hit.2

end FiniteTorsionCovers

open MullerSchupp.GroupComparisons (GroupLaw)
open WellNestedWordProblem.Geometry
attribute [local instance] Electric.Combing.toGroup
variable {G I:Type} [GroupLaw G] (H:I→Subgroup G) [DecidableEq (Coset H)]

theorem finite_covers_of_free {A:Type} [Group A] {J:Subgroup A} (h:Quasiconvex.FreeSub J) : FiniteTorsionCovers J := by
  obtain ⟨F,index,free⟩:=(WellNestedWordProblem.FreeIndex.isVirtuallyFree_iff_exists_finiteIndex_and_isFreeGroup _).mp h
  exact FiniteTorsionCovers.virtually_free F

theorem coset_finite_covers (covers:∀i,FiniteTorsionCovers (H i))
    (c:Finset (Coset H)) (live:c.Nonempty) : FiniteTorsionCovers (setwise G c) := by
  let _:=pointwise_finite_index G c
  obtain ⟨a,ha⟩:=live
  apply FiniteTorsionCovers.finite_extension ((pointwise G c).subgroupOf (setwise G c))
  apply FiniteTorsionCovers.pullback (restrict H c ⟨a,ha⟩) _ (covers a.label)
  intro x y eq
  have mul:a.coset.out⁻¹*x.val.val*a.coset.out=a.coset.out⁻¹*y.val.val*a.coset.out:=
    congrArg Subtype.val eq
  exact Subtype.ext (Subtype.ext (mul_left_cancel (mul_right_cancel mul)))

/-- At positive height, the construction of compatible peripheral
kernels works for cell groups with finite torsion-free covers. The
cell groups need not be virtually free. -/
theorem long_fillings_from_covers (covers:∀i,FiniteTorsionCovers (H i))
    (F:Family H) (K:∀i,Subgroup (H i)) [∀i,(K i).FiniteIndex]
    (bad:∀c:F.configs,Finset (setwise G c.val)) (outside:∀c,1∉bad c):
    Nonempty (Filling F K bad) := by
  classical
  have per (c:F.configs) := coset_finite_covers H covers c.val
    (Finset.card_pos.mp ((F.maximal c.val c.property).1 ▸ F.positive)) (bad c) (outside c)
  choose pre miss free using per
  choose N inside keep using fun c:F.configs=>filling_kernel H F.height c.val (F.maximal c.val c.property).1 K (pre c)
  exact ⟨⟨N,fun c x hx mem=>miss c x hx (inside c mem),fun c x hx=>free c x (inside c hx),keep⟩⟩

end WellNestedWordProblem.CubicalGeometry.Depth
#print axioms WellNestedWordProblem.CubicalGeometry.Depth.long_fillings_from_covers
