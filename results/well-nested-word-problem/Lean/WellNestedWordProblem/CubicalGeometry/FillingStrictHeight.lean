import WellNestedWordProblem.CubicalGeometry.FillingBoundedCosets
import WellNestedWordProblem.CubicalGeometry.FillingConfigurationImages

/-! At arbitrary positive height, any sufficiently deep compatible
peripherally finite filling of the deepest stabilizers strictly
decreases the height of the images of the original subgroup family. -/
namespace WellNestedWordProblem.CubicalGeometry.Depth
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.Walls.CubicalCenter
open WellNestedWordProblem.CubicalGeometry.Depth.FillingWords
open scoped Pointwise
attribute [local instance] Electric.Combing.toGroup
variable {G T I : Type} [GroupLaw G] [Fintype I] {ev:T→G} {H:I→Subgroup G} [DecidableEq (Coset H)]

def StrictDrop (F : Family H) {K : (i:I)→Subgroup (H i)} {bad : (c:F.configs)→Finset (setwise G c.val)} (f : Filling F K bad) : Prop :=
  let π := QuotientGroup.mk' f.kernel
  ∀[DecidableEq (Coset (fun i => (H i).map π))] (c : Finset (Coset (fun i => (H i).map π))),
    Infinite (pointwise (G⧸f.kernel) c) → c.card<F.depth

theorem strict_height_depth (m : Marking ev) (C : Nat) (hyp : Rips.FourPoint (wordDistance m) C)
    (qc : ∀i,∃S,IsQuasiconvex m (H i) S) (F : Family H) :
    ∃d : Nat,∀{K : (i:I)→Subgroup (H i)} {bad : (c:F.configs)→Finset (setwise G c.val)}
    (f : Filling F K bad),Deep m (fun c => (f.N c).toSubgroup) d → StrictDrop F f := by
  classical
  let P (c : F.configs) := setwise G c.val
  have qexists (c : F.configs) : ∃Q,IsQuasiconvex m (P c) Q := by
    have _ := pointwise_finite_index G c.val
    obtain ⟨Q,convex⟩ := pointwise_convex m C hyp H qc c.val
    exact finite_extension_convex m C hyp _ _ (pointwise_le G c.val) convex
  choose q cv using qexists
  let Q := Finset.univ.sup q
  have pc (c) : IsQuasiconvex m (P c) Q := by
    intro a fs ls k hk
    obtain ⟨z,hz,cl⟩ := cv c a fs ls k hk
    exact ⟨z,hz,cl.trans (Finset.le_sup (f:=q) (Finset.mem_univ c))⟩
  have qc₀ := qc
  choose k cvh using qc₀
  let S := Finset.univ.sup k
  have hc (i) : IsQuasiconvex m (H i) S := by
    intro a fs ls p hp
    obtain ⟨z,hz,cl⟩ := cvh i a fs ls p hp
    exact ⟨z,hz,cl.trans (Finset.le_sup (f:=k) (Finset.mem_univ i))⟩
  have am (c b : F.configs) (g : G) (large : Infinite (P c⊓(P b).map (MulAut.conj g).toMonoidHom : Subgroup G)) : c=b ∧ g∈P c := by
    obtain ⟨eq,mem⟩ := F.almost_malnormal c.val c.property b.val b.property g large
    exact ⟨Subtype.ext eq.symm,mem⟩
  obtain ⟨d1,R,thin⟩ := projected_phase_thin C Q hyp pc am
  obtain ⟨d2,U,convex⟩ := projected_phase_convex C Q S hyp pc hc am
  let pool := boundedPool m H (U+2*R)
  obtain ⟨d3,images⟩ := configuration_depth C Q hyp pc qc am pool
  refine ⟨max d1 (max d2 d3),?_⟩
  intro K bad f deep
  let A := G⧸f.kernel
  let _ : GroupLaw A := WNPlane.projectInstance
  let π := QuotientGroup.mk' f.kernel
  let N (c:F.configs) := (f.N c).toSubgroup
  have norm (c:F.configs) : (N c).Normal := (f.N c).isNormal'
  have ker : π.ker=Subgroup.normalClosure (relations P N) := by
    rw [QuotientGroup.ker_mk']
    apply congrArg Subgroup.normalClosure
    ext x
    exact ⟨fun ⟨c,h,mem,e⟩ => ⟨c,⟨h,mem⟩,e⟩,fun ⟨c,h,e⟩ => ⟨c,h.val,h.property,e⟩⟩
  have ok (i : I) : Compatible P N (H i) := by
    intro c x large n mem
    obtain ⟨k,_,eq⟩ := f.incident c i x⁻¹ large n mem
    have he : k.val=x*n.val*x⁻¹ := by simpa using eq
    exact he ▸ k.property
  have onto := QuotientGroup.mk'_surjective f.kernel
  let v := imageMarking m P π onto f.finite_peripheral
  let o := ordinaryImage m π onto
  have dt := deep.mono (Nat.le_max_left ..)
  have dc := (deep.mono (Nat.le_max_right ..)).mono (Nat.le_max_left ..)
  have di := (deep.mono (Nat.le_max_right ..)).mono (Nat.le_max_right ..)
  have thin' := thin norm dt π ker v o
  have close := convex norm dc π ker (fun c i => ok i c) v o
  let result (S : Group A) : Prop :=
    letI := S
    ∃ρ : G→*A,(∀x,ρ x=π x) ∧ ∀[DecidableEq (Coset (fun i => (H i).map ρ))]
      (c : Finset (Coset (fun i => (H i).map ρ))),Infinite (pointwise A c) →
      ∃s : Finset (Coset H),c.card≤s.card ∧ Infinite ((pointwise G s).map ρ)
  have lifted : result (Electric.Combing.toGroup A) := by
    let _ := Electric.Combing.toGroup A
    refine ⟨π,fun _ => rfl,?_⟩
    intro dec c live
    obtain ⟨a,s,inPool,move⟩ := translate_pool m π v o R U thin' (relative_le_ordinary m P π o v) close c live
    have img := images norm di π onto ker ok s inPool
    have move' : a⁻¹ • c=s.image (projectCoset H π) := by rw [←move,inv_smul_smul]
    have many := smul_infinite A a⁻¹ c live
    rw [move',←img] at many
    refine ⟨s,?_,many⟩
    rw [←move,Finset.card_smul_finset]
    exact Finset.card_image_le
  have agree : Electric.Combing.toGroup A=QuotientGroup.Quotient.group f.kernel := Group.ext rfl
  obtain ⟨ρ,same,all_⟩ := (congrArg result agree).mp lifted
  have eq : ρ=π := MonoidHom.ext same
  subst ρ
  intro dec c live
  obtain ⟨s,card,many⟩ := all_ c live
  let _ := many
  have orig : Infinite (pointwise G s) := Infinite.of_surjective (π.subgroupMap _) (π.subgroupMap_surjective _)
  have maxheight := F.height s orig
  by_contra! high
  have eq : s.card=F.depth := le_antisymm maxheight (high.trans card)
  exact @not_finite _ many (f.finite_deep_image s eq)

#print axioms strict_height_depth
end WellNestedWordProblem.CubicalGeometry.Depth
