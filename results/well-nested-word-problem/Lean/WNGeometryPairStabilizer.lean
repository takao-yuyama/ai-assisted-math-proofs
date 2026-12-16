import WNGeometryPolePairFiniteness
import WNGeometryTorsionFreeCyclic

/-! The setwise stabilizer of a rational pole pair is virtually cyclic.
This uses local finiteness of the actual translates near each pair
of distinct boundary points. -/
namespace WellNestedWordProblem.Geometry.RayBoundary
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open Set
attribute [local instance] Electric.Combing.toGroup
variable {G T:Type} [GroupLaw G] {ev:T→G}

def boundaryStab {X:Type} [TopologicalSpace X] (α:G→*X≃ₜX) (P:Set X) : Subgroup G where
  carrier := {g | α g '' P=P}
  one_mem' := by change α 1 '' P=P; rw [map_one]; exact image_id P
  mul_mem' {a b} ha hb := by
    change α (a*b) '' P=P; rw [map_mul]
    change (fun x=>α a (α b x)) '' P=P; rw [←image_image,show α b '' P=P from hb]; exact ha
  inv_mem' {a} ha := by
    change α a⁻¹ '' P=P; rw [map_inv]
    change (α a).symm '' P=P
    conv_lhs => rw [←show α a '' P=P from ha]
    rw [(α a).image_symm,(α a).preimage_image]

theorem index_of_cosets {H:Subgroup G} (h:G) (hh:h∈H)
    (small:(Set.range (fun x:H=>Schreier.vertex h x.val⁻¹)).Finite) :
    (Subgroup.zpowers (⟨h,hh⟩:H)).FiniteIndex := by
  classical
  let z:H:=⟨h,hh⟩
  let U:=Set.range (fun x:H=>Schreier.vertex h x.val⁻¹)
  let _ : Finite U := small.to_subtype
  let r (v:U):H:=Classical.choose v.property
  have spec (v:U) : Schreier.vertex h (r v).val⁻¹=v.val := Classical.choose_spec v.property
  apply Subgroup.finiteIndex_iff_finite_quotient.mpr
  apply Finite.of_surjective (fun v:U=>(r v:H ⧸ Subgroup.zpowers z))
  intro q; induction q using QuotientGroup.induction_on with
  | H x =>
    let v:U:=⟨_,⟨x,rfl⟩⟩
    refine ⟨v,Quotient.sound (QuotientGroup.leftRel_apply.mpr ?_)⟩
    obtain ⟨k,eq⟩:= (Schreier.same_coset h (r v).val⁻¹ x.val⁻¹).mp (spec v)
    have rel:=congrArg Inv.inv eq
    simp only [inv_inv,mul_inv_rev] at rel
    apply Subgroup.mem_zpowers_iff.mpr; refine ⟨-k,Subtype.ext ?_⟩
    change h^(-k)=(r v).val⁻¹*x.val; rw [zpow_neg,rel]; group

theorem pole_stabilizer_index (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
    {h:G} (inj:Function.Injective (fun z:Int=>h^z)) {p q:Boundary (wordDistance m) (1:G)} (ne:p≠q)
    (pos:Shadows m (repr p) (fun n=>h^n)) (neg:Shadows m (repr q) (fun n=>h⁻¹^n)) :
    ∃hh:h∈boundaryStab (boundaryAction m C hyp) {p,q},(Subgroup.zpowers (⟨h,hh⟩:boundaryStab (boundaryAction m C hyp) {p,q})).FiniteIndex := by
  classical
  let α:=boundaryAction m C hyp; let P:=({p,q}:Set _); let H:=boundaryStab α P
  have inv:Function.Injective (fun z:Int=>h⁻¹^z) := by intro i j e; exact inj (by simpa using e)
  have pp:α h p=p:=fixed_shadow m C hyp p inj pos
  have qq:α h q=q:=(fixes_power_iff m C hyp inv neg h).mpr ⟨1,by decide,by simp⟩
  have hh:h∈H := by change α h '' ({p,q}:Set _)={p,q}; simp [pp,qq]
  refine ⟨hh,index_of_cosets h hh ?_⟩
  have sep:Disjoint ({p}:Set _) {q} := by simpa using ne
  have sp:=finitely_many_pole_cosets m C hyp inj pos neg (isCompact_singleton (x:=p)) (isCompact_singleton (x:=q)) sep
  have sq:=finitely_many_pole_cosets m C hyp inj pos neg (isCompact_singleton (x:=q)) (isCompact_singleton (x:=p)) sep.symm
  apply (sp.union sq).subset; rintro _ ⟨x,rfl⟩
  let v:=Schreier.vertex h x.val⁻¹; let r:=Schreier.normal m h v
  obtain ⟨j,jr⟩:∃j:Int,r=h^j*x.val⁻¹ := (Schreier.same_coset h _ _).mp (Schreier.normal_coset m h v).symm
  have membership:r⁻¹∈H := H.inv_mem (jr ▸ H.mul_mem (H.zpow_mem hh j) (H.inv_mem x.property))
  have eq:α r⁻¹ '' P=P := membership
  have lp:α r⁻¹ p∈P:=eq ▸ mem_image_of_mem (α r⁻¹) (show p∈P by simp [P])
  have lq:α r⁻¹ q∈P:=eq ▸ mem_image_of_mem (α r⁻¹) (show q∈P by simp [P])
  have dif:α r⁻¹ p≠α r⁻¹ q := (α r⁻¹).injective.ne ne
  change (α r⁻¹ p=p ∧ α r⁻¹ q=q) ∨ (α r⁻¹ p=q ∧ α r⁻¹ q=p)
  simp only [P,mem_insert_iff,mem_singleton_iff] at lp lq
  rcases lp with l|l <;> rcases lq with r|r
  · exact (dif (l.trans r.symm)).elim
  · exact Or.inl ⟨l,r⟩
  · exact Or.inr ⟨l,r⟩
  · exact (dif (l.trans r.symm)).elim

theorem pole_stabilizer_commutes (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
    (tf:∀x:G,IsOfFinOrder x → x=1) {h:G} (inj:Function.Injective (fun z:Int=>h^z)) {p q:Boundary (wordDistance m) (1:G)} (ne:p≠q)
    (pos:Shadows m (repr p) (fun n=>h^n)) (neg:Shadows m (repr q) (fun n=>h⁻¹^n)) (d:G)
    (stabilizes:(boundaryAction m C hyp d) '' ({p,q}:Set _)={p,q}) : Commute d h := by
  let H:=boundaryStab (boundaryAction m C hyp) ({p,q}:Set _)
  obtain ⟨hh,finite⟩:=pole_stabilizer_index m C hyp inj ne pos neg
  let z:H:=⟨h,hh⟩
  let _ : Group.IsVirtuallyCyclic H := ⟨⟨Subgroup.zpowers z,inferInstance,finite⟩⟩
  let _ : IsCyclic H := CyclicStabilizers.torsionfree_cyclic (fun x tor=>by
    apply Subtype.ext; apply tf; obtain ⟨n,pn,pw⟩:=tor.exists_pow_eq_one
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n,pn,congrArg Subtype.val pw⟩)
  let _ : CommGroup H := IsCyclic.commGroup
  exact congrArg Subtype.val (mul_comm (⟨d,stabilizes⟩:H) z)

#print axioms pole_stabilizer_commutes
end WellNestedWordProblem.Geometry.RayBoundary
