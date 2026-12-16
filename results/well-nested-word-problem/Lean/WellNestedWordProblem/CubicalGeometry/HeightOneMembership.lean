import WellNestedWordProblem.CubicalGeometry.FillingPeripheralPreimage
import WellNestedWordProblem.CubicalGeometry.FillingHyperbolicFillings

/-! At height one the infinite cell groups are conjugates of
peripherals. A finite list of prescribed membership tests in the
original cell groups can therefore be preserved by a long filling. -/
namespace WellNestedWordProblem.CubicalGeometry.Depth
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.Walls.CubicalCenter
open scoped Pointwise
attribute [local instance] Electric.Combing.toGroup
variable {G T I : Type} [GroupLaw G] [Fintype I] {ev : T→G} {H : I→Subgroup G} [DecidableEq (Coset H)]

omit [Fintype I] in
theorem infinite_conjugate_peripheral (F : Family H) (one : F.depth=1) (i : I) [Infinite (H i)] :
    ∃(c : F.configs) (g : G), setwise G c.val=(H i).map (MulAut.conj g).toMonoidHom := by
  let u := representative H i 1
  have orig : pointwise G {u}=H i := by ext x; rw [mem_fixingSubgroup_iff]; simp [u,fixes_rep]
  obtain ⟨g,mem⟩ := F.complete {u} ((Finset.card_singleton _).trans one.symm) (orig ▸ inferInstance)
  let c : F.configs := ⟨g • {u},mem⟩
  refine ⟨c,g,?_⟩
  rw [←orig,←smul_pointwise]
  change setwise G (g • {u})=pointwise G (g • {u})
  rw [Finset.smul_finset_singleton]
  ext t
  change t • ({g • u} : Finset (Coset H))={g • u} ↔ _
  rw [mem_fixingSubgroup_iff]
  simp

theorem height_one_test (m : Marking ev) (F : Family H) (one : F.depth=1) (i : I) (g : G) :
    ∃r : Nat,∀{A : Type} [Group A] (π : G→*A), Set.InjOn π {x | m.norm.len x≤r} →
      (∀(c : F.configs) (x : G),m.norm.len x≤r → π x∈(setwise G c.val).map π → x∈setwise G c.val) →
      π g∈(H i).map π → g∈H i := by
  classical
  cases finite_or_infinite (H i) with
  | inl fin =>
    let _ := Fintype.ofFinite (H i)
    let r := Finset.univ.sup (fun x : H i => m.norm.len x.val)
    refine ⟨max r (m.norm.len g),?_⟩
    intro A _ π inj _ image
    obtain ⟨h,mem,same⟩ := image
    have small : m.norm.len h≤r := Finset.le_sup (f:=fun x : H i => m.norm.len x.val) (Finset.mem_univ (⟨h,mem⟩:H i))
    exact inj (small.trans (Nat.le_max_left ..)) (Nat.le_max_right ..) same ▸ mem
  | inr live =>
    obtain ⟨c,t,eq⟩ := infinite_conjugate_peripheral F one i
    let v := MulAut.conj t g
    refine ⟨m.norm.len v,?_⟩
    intro A _ π _ per image
    obtain ⟨h,mem,same⟩ := image
    have actual := per c v le_rfl (by
      refine ⟨MulAut.conj t h,eq ▸ ⟨h,mem,rfl⟩,?_⟩
      simp [v,MulAut.conj_apply,same])
    obtain ⟨z,hz,ez⟩ := eq ▸ actual
    exact (MulAut.conj t).injective ez ▸ hz

theorem height_one_tests (m : Marking ev) (C : Nat) (hyp : Rips.FourPoint (wordDistance m) C)
    (qc : ∀i,∃Q,IsQuasiconvex m (H i) Q) (vf : ∀i,FreeSub (H i)) (F : Family H) (one : F.depth=1)
    {J : Type} [Fintype J] (sub : J→I) (elt : J→G) :
    ∃r d : Nat,∀{K : ∀i,Subgroup (H i)} {bad : ∀c : F.configs,Finset (setwise G c.val)}
      (f : Filling F K bad), FillingWords.Deep m (fun c => (f.N c).toSubgroup) d →
      Set.InjOn (QuotientGroup.mk' f.kernel) {x | m.norm.len x≤r} →
      ∀j,(QuotientGroup.mk' f.kernel) (elt j)∈(H (sub j)).map (QuotientGroup.mk' f.kernel) → elt j∈H (sub j) := by
  classical
  choose r test using fun j => height_one_test m F one (sub j) (elt j)
  let R := Finset.univ.sup r
  let P (c : F.configs) := setwise G c.val
  have close (c : F.configs) : ∃Q,IsQuasiconvex m (P c) Q := by
    have pos := Finset.card_pos.mp ((F.maximal c.val c.property).1 ▸ F.positive)
    exact (coset_peripheral_geometry m C hyp H qc vf c.val pos).1
  choose q hold using close
  obtain ⟨D,pre⟩ := FillingWords.peripheral_preimage C (Finset.univ.sup q) hyp (P:=P) (by
    intro c a h1 h2 j hj
    obtain ⟨t,ht,near⟩ := hold c a h1 h2 j hj
    exact ⟨t,ht,near.trans (Finset.le_sup (f:=q) (Finset.mem_univ c))⟩) (by
    intro c d g overlap
    obtain ⟨eq,mem⟩ := F.almost_malnormal c.val c.property d.val d.property g overlap
    exact ⟨Subtype.ext eq.symm,mem⟩)
  refine ⟨R,D*(6+(R+1)),?_⟩
  intro K bad f depth inj j image
  let π := QuotientGroup.mk' f.kernel
  let N (c : F.configs) := (f.N c).toSubgroup
  have ker : π.ker=Subgroup.normalClosure (FillingWords.relations P N) := by
    rw [QuotientGroup.ker_mk']
    apply congrArg Subgroup.normalClosure
    ext x
    exact ⟨fun ⟨c,h,mem,e⟩ => ⟨c,⟨h,mem⟩,e⟩,fun ⟨c,h,e⟩ => ⟨c,h.val,h.property,e⟩⟩
  have bound : r j≤R := Finset.le_sup (f:=r) (Finset.mem_univ j)
  apply test j π (inj.mono (fun _ le => le_trans le bound)) _ image
  intro c x small img
  exact pre R (fun c => (f.N c).isNormal') depth π ker c x (small.trans bound) img

#print axioms height_one_tests
end WellNestedWordProblem.CubicalGeometry.Depth
