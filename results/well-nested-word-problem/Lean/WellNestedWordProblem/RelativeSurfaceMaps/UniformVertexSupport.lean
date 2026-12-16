import WellNestedWordProblem.RelativeSurfaceMaps.RootSupport
import WellNestedWordProblem.RelativeSurfaceMaps.PhysicalCenters
namespace WellNestedWordProblem.RelativeSurfaceMaps.MarkedAtlas.RelativeTree.Atlas
open MullerSchupp.GroupTree WNPlane.FreeFactors WellNestedWordProblem.BassSerre WellNestedWordProblem.BassSerre.CyclicVertex WellNestedWordProblem.RelativeSurfaceMaps.AxisCore WellNestedWordProblem.GraphPair.Whitehead WellNestedWordProblem.RelativeSurfaceMaps
attribute [local instance] WNPlane.projectInstance
variable {B V L:Type} [Fintype B] [DecidableEq B] [Fintype L] {t:Rooted V} {a:Action (FreeGroup B) V t} (A:Atlas a)
variable (root:L→FreeGroup B) (X:Orbit a→Type) [∀v,Fintype (X v)] [∀v,DecidableEq (X v)]
variable (basis:∀v,Fix a (A.domain.point v)≃*FreeGroup (X v))
variable (noncyclic:∀v:A.Old,¬IsMulCommutative (Fix a (A.domain.point v.val)))

include basis noncyclic in
theorem local_rank (v:Orbit a):Nat.card (X v)≤Nat.card B:=by
  classical
  let _:=A.finite_orbits
  let _:=finite_edge_classes A.edges
  let _:=Fintype.ofFinite (Orbit a)
  let _:=Fintype.ofFinite (EdgeClass a)
  have eu:=RigidCopies.tree_euler A.domain (MulEquiv.refl (FreeGroup B)) A.no basis A.gen A.spans (LeafQuotients.live_generator A)
  have pos (j:Orbit a):0<Nat.card (X j):=by
    apply Finite.card_pos_iff.mpr
    cases s:A.side j
    · exact LeafQuotients.basis_at_center A ⟨j,s⟩ (basis j)
    · let _:=many_basis (basis j) (noncyclic ⟨j,s⟩)
      infer_instance
  let reduced (j:Orbit a):=Nat.card (X j)-1
  have counts (j:Orbit a):Nat.card (X j)=1+reduced j:=by have h:=pos j;dsimp [reduced];omega
  have sub:=Finset.single_le_sum (fun j _=>Nat.zero_le (reduced j)) (Finset.mem_univ v)
  rw [Nat.card_sigma] at eu
  simp_rw [counts] at eu
  rw [Finset.sum_add_distrib] at eu
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,Nat.cast_id,←Nat.card_eq_fintype_card] at eu
  have h:=counts v;omega

noncomputable def uniformBall:Finset (FreeGroup B):=(BoundaryCut.norm_ball
    (4*Nat.card B*Nat.card {x:FreeGroup B // FreeGroup.norm x ≤ supportPeriod root})).toFinset

include basis noncyclic in
theorem old_support (good:∀l,root l≠1) (clean:A.DistinctCenters) (support:A.Supported root)
    (o:A.Old) (irr:¬HasFreeSplitting (fun i=>((basis o.val) (A.rim o i)).toWord)):
    ∃(g:FreeGroup B)(F:Finset (FreeGroup B)),F⊆uniformBall root ∧
      Fix a (A.domain.point o.val)=(Subgroup.closure (F:Set (FreeGroup B))).map (MulAut.conj g).toMonoidHom:=by
  classical
  let R:=A.supportedRoots root good clean support o
  let H:=Fix a (A.domain.point o.val)
  let _:=many_basis (basis o.val) (noncyclic o)
  let hfg:Group.FG H:=Group.fg_of_surjective (f:=(basis o.val).symm.toMonoidHom) (basis o.val).symm.surjective
  have alive:H≠⊥:=by
    intro eq
    apply noncyclic o
    change IsMulCommutative H
    rw [eq];infer_instance
  have signed_:¬HasFreeSplitting (fun i=>((basis o.val) (R.shift i)).toWord):=
    signed_irreducible (basis o.val) (A.rim o) (A.portSign o) irr
  obtain ⟨g,F,small,eq⟩:=CoreGraph.bounded_generators R ((Group.fg_iff_subgroup_fg H).mp hfg) alive (basis o.val) signed_
  refine ⟨g,F,fun z hz=>?_,eq.symm⟩
  have rank:=A.local_rank X basis noncyclic o.val
  have step:=small z hz
  change FreeGroup.norm z+1≤4*Nat.card (X o.val)*Nat.card {x:FreeGroup B // FreeGroup.norm x ≤ supportPeriod root} at step
  apply (BoundaryCut.norm_ball _).mem_toFinset.mpr
  exact (Nat.le_of_lt step).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 rank))

theorem translate_fix {G U:Type} [Group G] {s:Rooted U} (b:Action G U s) (k:G) (v:U):
    Fix b (b.act k v)=(Fix b v).map (MulAut.conj k).toMonoidHom:=by
  ext z
  constructor
  · intro member
    have old:=Cylinders.conjugate_fixes (a:=b) k⁻¹ (show b.act z (b.act k v)=b.act k v from member)
    have undo:b.act k⁻¹ (b.act k v)=v:=by rw [←act_mul,inv_mul_cancel,act_one]
    rw [undo] at old
    refine ⟨(MulAut.conj k⁻¹) z,old,?_⟩
    simp [MulAut.conj_apply];group
  · rintro ⟨h,hv,rfl⟩;exact Cylinders.conjugate_fixes (a:=b) k hv

include basis noncyclic in
theorem actual_support (good:∀l,root l≠1) (clean:A.DistinctCenters) (support:A.Supported root)
    (v:V) (old:A.side (orbitOf a v)=true)
    (irr:¬HasFreeSplitting (fun i=>((basis (orbitOf a v)) (A.rim ⟨_,old⟩ i)).toWord)):
    ∃(g:FreeGroup B)(F:Finset (FreeGroup B)),F⊆uniformBall root ∧
      Fix a v=(Subgroup.closure (F:Set (FreeGroup B))).map (MulAut.conj g).toMonoidHom:=by
  let o:A.Old:=⟨orbitOf a v,old⟩
  obtain ⟨g,F,sub,eq⟩:=A.old_support root X basis noncyclic good clean support o irr
  let k:=coord A.domain v
  have move:a.act k (A.domain.point o.val)=v:=locates A.domain v
  refine ⟨k*g,F,sub,?_⟩
  rw [←move,translate_fix,eq,Subgroup.map_map,map_mul]
  rfl

#print axioms actual_support
end WellNestedWordProblem.RelativeSurfaceMaps.MarkedAtlas.RelativeTree.Atlas
