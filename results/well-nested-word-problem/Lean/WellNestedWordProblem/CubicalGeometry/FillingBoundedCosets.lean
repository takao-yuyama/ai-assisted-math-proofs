import WellNestedWordProblem.CubicalGeometry.FillingPhaseCenters
import WellNestedWordProblem.CubicalGeometry.FillingProjectedCosets

/-! Configurations with infinite common stabilizer in the quotient
are translates of projected configurations drawn from one finite
pool of original labelled cosets. -/
namespace WellNestedWordProblem.CubicalGeometry.Depth.FillingWords
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.TriangleCore
open scoped Pointwise
attribute [local instance] Electric.Combing.toGroup
variable {G A T U J : Type} [GroupLaw G] [GroupLaw A] {ev:T→G} {ev':U→A} {H:J→Subgroup G}

noncomputable def boundedPool [Fintype J] (m : Marking ev) (H : J→Subgroup G) (L:Nat) : Finset (Coset H) := by
  classical
  exact Finset.univ.biUnion (fun j => (MullerSchupp.Treewidth.finiteBall m 1 L).toFinset.image (representative H j))

theorem boundedPool_mem [Fintype J] (m : Marking ev) (H : J→Subgroup G) (L:Nat) (j:J) (g:G) (len : m.norm.len g≤L) :
    representative H j g∈boundedPool m H L := by
  classical
  apply Finset.mem_biUnion.mpr
  refine ⟨j,Finset.mem_univ _,Finset.mem_image.mpr ⟨g,List.mem_toFinset.mpr ?_,rfl⟩⟩
  apply MullerSchupp.Treewidth.contains_ball
  change m.norm.len ((1:G)⁻¹*g)≤L
  simpa only [inv_one,one_mul] using len

theorem translate_pool [Fintype J] (m : Marking ev) (π : G→*A) (v : Marking ev') (o : Marking (fun t => π (ev t)))
    (R S : Nat) (thin : PhaseThin (wordDistance v) (wordDistance o) R)
    (contract : ∀x y,(wordDistance v).d x y≤(wordDistance o).d x y)
    (qc : ∀j,PhaseConvex (wordDistance v) (wordDistance o) ((H j).map π : Set A) S)
    [DecidableEq (Coset (fun i => (H i).map π))]
    (c : Finset (Coset (fun j => (H j).map π))) (large : Infinite (pointwise A c)) :
    ∃a:A,∃s:Finset (Coset H),s⊆boundedPool m H (S+2*R) ∧ a • s.image (projectCoset H π)=c := by
  classical
  let U (j:J) := (H j).map π
  let r (x:c) := x.val.coset.out
  have lots : {g:A | ∀x:c,(r x)⁻¹*g*r x∈U x.val.label}.Infinite := by
    have eq : {g:A | ∀x:c,(r x)⁻¹*g*r x∈U x.val.label}=(pointwise A c : Set A) := Set.ext (fun g => (fixed_cosets U c).symm)
    rw [eq]
    let _ := large
    exact Set.infinite_coe_iff.mp (inferInstance : Infinite (pointwise A c))
  obtain ⟨a,centre⟩ := phase_coset_center v o R S thin contract (fun x:c => U x.val.label) r (fun x => qc x.val.label) lots
  have pick (x:c) : ∃g:G,m.norm.len g≤S+2*R ∧ a • projectCoset H π (representative H x.val.label g)=x.val := by
    obtain ⟨h,hh,small⟩ := centre x
    obtain ⟨g,eq,len⟩ := norm_ball_lift m π o (a⁻¹*(r x*h))
    refine ⟨g,len.trans small,?_⟩
    rw [project_rep,eq]
    have e := translate_rep U a x.val.label (a⁻¹*(r x*h)) 1 (U x.val.label).one_mem
    have e' : representative U x.val.label (r x*h)=a • representative U x.val.label (a⁻¹*(r x*h)) := by simpa [mul_assoc] using e
    rw [←e']
    have stay : representative U x.val.label (r x*h)=representative U x.val.label (r x) := congrArg (Coset.mk x.val.label) (QuotientGroup.mk_mul_of_mem _ hh)
    exact stay.trans (own_rep U x.val)
  choose g size proj using pick
  let F (x:c) := representative H x.val.label (g x)
  let s := Finset.univ.image F
  refine ⟨a,s,?_,?_⟩
  · intro u mem
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp mem
    exact boundedPool_mem m H _ _ _ (size x)
  · ext u
    constructor
    · intro hu
      obtain ⟨t,ht,rfl⟩ := Finset.mem_smul_finset.mp hu
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hy
      exact proj x ▸ x.property
    · intro hu
      let x : c := ⟨u,hu⟩
      exact Finset.mem_smul_finset.mpr ⟨_,Finset.mem_image.mpr ⟨_,Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩,rfl⟩,proj x⟩

#print axioms translate_pool
end WellNestedWordProblem.CubicalGeometry.Depth.FillingWords
