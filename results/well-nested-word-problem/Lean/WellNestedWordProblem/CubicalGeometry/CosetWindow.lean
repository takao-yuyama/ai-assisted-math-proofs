import WellNestedWordProblem.CubicalGeometry.TaggedCosets
import WellNestedWordProblem.CubicalGeometry.DeepestPeripherals
import WNQuasiconvexHeightOrbits

/-! Construction of the finite almost malnormal peripheral family from
the deepest intersections of a finite family of quasiconvex subgroups. -/
namespace WellNestedWordProblem.CubicalGeometry.Depth
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Quasiconvex
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open scoped Pointwise
attribute [local instance] Electric.Combing.toGroup
variable {G T I : Type} [GroupLaw G] {ev : T → G} [Fintype I]

theorem coset_window (m : Marking ev) (C Q : Nat) (hyp : Rips.FourPoint (wordDistance m) C)
    (H : I → Subgroup G) [DecidableEq (Coset H)] (qc : ∀ i, IsQuasiconvex m (H i) Q) :
    ∃ W : Finset (Coset H), ∀ c : Finset (Coset H), Infinite (pointwise G c) → ∃ g : G, g • c ⊆ W := by
  classical
  let B := (MullerSchupp.Treewidth.finiteBall m 1 (Q+4*C)).toFinset
  let W := Finset.univ.biUnion (fun i : I => B.image (representative H i))
  refine ⟨W,?_⟩
  intro c inf_
  have big : {g : G | ∀ a : c, a.val.coset.out⁻¹*g*a.val.coset.out ∈ H a.val.label}.Infinite := by
    have eq : {g : G | ∀ a : c, a.val.coset.out⁻¹*g*a.val.coset.out ∈ H a.val.label} = (pointwise G c : Set G) :=
      Set.ext (fun _ => (fixed_cosets H c).symm)
    rw [eq]
    exact Set.infinite_coe_iff.mp inf_
  obtain ⟨y, hit⟩ := coset_representatives m C Q hyp (fun a : c => H a.val.label)
    (fun a : c => a.val.coset.out) (fun a => qc a.val.label) big
  refine ⟨y⁻¹,?_⟩
  intro q hq
  obtain ⟨u,hu,rfl⟩ := Finset.mem_smul_finset.mp hq
  obtain ⟨z,zb,eq⟩ := hit ⟨u,hu⟩
  apply Finset.mem_biUnion.mpr
  refine ⟨u.label,Finset.mem_univ _,Finset.mem_image.mpr ⟨z,List.mem_toFinset.mpr zb,?_⟩⟩
  have re : u = representative H u.label (y*z) := (own_rep H u).symm.trans (congrArg (Coset.mk u.label) eq)
  have tr : representative H u.label (y*z) = y • representative H u.label z := by
    change Coset.mk _ _ = Coset.mk _ (y • (QuotientGroup.mk z : G ⧸ H u.label))
    rw [MulAction.Quotient.smul_coe]
    rfl
  symm
  simpa using congrArg (fun x : Coset H => y⁻¹ • x) (re.trans tr)

structure Family (H : I → Subgroup G) [DecidableEq (Coset H)] where
  depth : Nat
  positive : 0 < depth
  height : ∀ c : Finset (Coset H), Infinite (pointwise G c) → c.card ≤ depth
  configs : Finset (Finset (Coset H))
  nonempty_configs : configs.Nonempty
  maximal : ∀ c ∈ configs, c.card = depth ∧ Infinite (pointwise G c)
  complete : ∀ c : Finset (Coset H), c.card = depth → Infinite (pointwise G c) → ∃ g : G, g • c ∈ configs
  almost_malnormal : ∀ c ∈ configs, ∀ d ∈ configs, ∀ g : G,
    Infinite (setwise G c ⊓ (setwise G d).map (MulAut.conj g).toMonoidHom : Subgroup G) →
    d = c ∧ g ∈ setwise G c
  commensurators : ∀ c ∈ configs, Subgroup.Commensurable.commensurator (pointwise G c) = setwise G c

theorem induced_family (m : Marking ev) (C Q : Nat) (hyp : Rips.FourPoint (wordDistance m) C)
    (H : I → Subgroup G) [DecidableEq (Coset H)] (qc : ∀ i, IsQuasiconvex m (H i) Q)
    (i : I) (live : Infinite (H i)) : Nonempty (Family H) := by
  classical
  obtain ⟨window,center⟩ := coset_window m C Q hyp H qc
  have bound (c : Finset (Coset H)) (inf_ : Infinite (pointwise G c)) : c.card ≤ window.card := by
    obtain ⟨g,keep⟩ := center c inf_
    have card : (g • c).card = c.card := Finset.card_image_of_injective _ (MulAction.injective g)
    exact card ▸ Finset.card_le_card keep
  let possible (n : Nat) := ∃ c : Finset (Coset H), c.card = n ∧ Infinite (pointwise G c)
  let u := representative H i 1
  have eq : pointwise G {u} = H i := by
    ext g
    rw [mem_fixingSubgroup_iff]
    simp [u,fixes_rep]
  have positive : possible 1 := ⟨{u},Finset.card_singleton _,eq ▸ live⟩
  have one := positive
  obtain ⟨s,size,infinite_⟩ := one
  have dim := size ▸ bound s infinite_
  let h := Nat.findGreatest possible window.card
  have realized : possible h := Nat.findGreatest_spec dim positive
  have high (c : Finset (Coset H)) (inf_ : Infinite (pointwise G c)) : c.card ≤ h :=
    Nat.le_findGreatest (bound c inf_) ⟨c,rfl,inf_⟩
  obtain ⟨S,ok,unique,cov⟩ := finite_representatives G window center h
  obtain ⟨c,sz,ic⟩ := realized
  obtain ⟨g,hg⟩ := cov c sz ic
  refine ⟨⟨h,Nat.findGreatest_pos.mpr ⟨1,by decide,dim,positive⟩,high,S,⟨_,hg⟩,ok,cov,?_,?_⟩⟩
  · intro a ha b hb x large
    have same := deepest_malnormal G high (ok a ha).1 (ok b hb).1 x large
    have identical := unique a ha b hb x same
    exact ⟨identical,identical ▸ same⟩
  · intro a ha
    exact deepest_commensurator G high a (ok a ha).1 (ok a ha).2

#print axioms induced_family
end WellNestedWordProblem.CubicalGeometry.Depth
