import WellNestedWordProblem.CubicalGeometry.InducedCofinalFillings
import WellNestedWordProblem.CubicalGeometry.InducedReducedPresentations
import WellNestedWordProblem.CubicalGeometry.FillingStrictHeight

/-! Simultaneous local presentations, depth descent, arbitrary
constraints on induced peripheral covers, and injectivity on a
chosen ambient ball. All assertions refer to the same filling. -/
namespace WellNestedWordProblem.CubicalGeometry.Depth.Incidence
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.Walls.CubicalCenter
open WellNestedWordProblem.CubicalGeometry.Depth.FillingWords
attribute [local instance] Electric.Combing.toGroup
variable {G T I : Type} [GroupLaw G] [Fintype I] {ev:T→G} {H:I→Subgroup G} [DecidableEq (Coset H)]

def ReducedPresentation {F:Family H} {K:(i:I)→Subgroup (H i)} {bad:(c:F.configs)→Finset (setwise G c.val)}
    (f:Filling F K bad) (i:I) : Prop :=
    ∃S:Finset (Incidence F i),
      (∀a∈S,∀b∈S,∀h:H i,Infinite (a.peripheral⊓b.peripheral.map (MulAut.conj h).toMonoidHom : Subgroup (H i)) → a=b ∧ h∈a.peripheral) ∧
      Nonempty ((H i⧸Subgroup.normalClosure (⋃a:S,((a.val.kernel f).map a.val.peripheral.subtype : Set (H i)))) ≃*
        (H i).map (QuotientGroup.mk' f.kernel))

theorem refined_presentations (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
    (qc:∀i,∃Q,IsQuasiconvex m (H i) Q) (covers:∀i,FiniteTorsionCovers (H i)) (F:Family H)
    (K:(i:I)→Subgroup (H i)) [∀i,(K i).FiniteIndex]
    (bad:(c:F.configs)→Finset (setwise G c.val)) (avoid:∀c,1∉bad c)
    (U:(i:I)→(a:Incidence F i)→Subgroup a.peripheral) [∀i a,(U i a).FiniteIndex] (L extra:Nat) :
    ∃f:Filling F K bad,Deep m (fun c=>(f.N c).toSubgroup) extra ∧ StrictDrop F f ∧
      (∀i (a:Incidence F i),a.kernel f≤U i a) ∧
      (∀c:F.configs,((QuotientGroup.mk' f.kernel).comp (setwise G c.val).subtype).ker=(f.N c).toSubgroup) ∧
      Set.InjOn (QuotientGroup.mk' f.kernel) {g | m.norm.len g≤L} ∧ ∀i,ReducedPresentation f i := by
  classical
  let P (c:F.configs) := setwise G c.val
  choose q cv using fun c:F.configs => setwise_convex m C hyp H qc c.val
  let Q := Finset.univ.sup q
  have uniform (c) : IsQuasiconvex m (P c) Q := by
    intro a fs ls k hk
    obtain ⟨z,hz,cl⟩ := cv c a fs ls k hk
    exact ⟨z,hz,cl.trans (Finset.le_sup (f:=q) (Finset.mem_univ c))⟩
  obtain ⟨D,long⟩ := long_injective C Q hyp uniform (by
    intro c b g live
    obtain ⟨eq,mem⟩ := F.almost_malnormal c.val c.property b.val b.property g live
    exact ⟨Subtype.ext eq.symm,mem⟩)
  obtain ⟨r,drop⟩ := strict_height_depth m C hyp qc F
  obtain ⟨s,rows⟩ := induced_kernel_depth m C hyp qc F
  let bound := max (D*(6+(L+L))) (max extra (max r s))
  obtain ⟨f,deep,small⟩ := cofinal m covers F K bad avoid U bound
  let N (c:F.configs) := (f.N c).toSubgroup
  have cut {k:Nat} (le:k≤bound) : Deep m N k := deep.mono le
  have rel : relations P N=f.relations := by
    ext x
    exact ⟨fun ⟨c,h,e⟩=>⟨c,h.val,h.property,e⟩,fun ⟨c,h,mem,e⟩=>⟨c,⟨h,mem⟩,e⟩⟩
  obtain ⟨per,ball⟩ := long (L+L) (fun c=>(f.N c).isNormal') (cut (by dsimp [bound]; omega))
  rw [rel] at per ball
  have exact_ (c:F.configs) : ((QuotientGroup.mk' f.kernel).comp (P c).subtype).ker=N c := by
    ext x
    exact (QuotientGroup.eq_one_iff x.val).trans (per c x)
  refine ⟨f,cut (by dsimp [bound]; omega),drop f (cut (by dsimp [bound]; omega)),small,exact_,?_,?_⟩
  · intro x hx y hy same
    have len : m.norm.len (x⁻¹*y)≤L+L := (m.norm.mult x⁻¹ y).trans (Nat.add_le_add ((m.norm.inverse x).le.trans hx) hy)
    exact inv_mul_eq_one.mp (ball _ (QuotientGroup.eq.mp same) len)
  · exact fun i=>reduced_presentation f i exact_ (rows f (cut (by dsimp [bound]; omega)) i)

#print axioms refined_presentations
end WellNestedWordProblem.CubicalGeometry.Depth.Incidence
