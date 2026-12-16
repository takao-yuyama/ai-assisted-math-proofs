import WellNestedWordProblem.CubicalGeometry.FiniteTorsionCovers
import WellNestedWordProblem.CubicalGeometry.FillingInjectivity
import WellNestedWordProblem.CubicalGeometry.LongFillings

/-! Finite-index fillings of the induced peripheral structure can be chosen
to preserve any prescribed ordinary ball and to embed each full finite
peripheral quotient into the ambient quotient. -/
namespace WellNestedWordProblem.CubicalGeometry.Depth
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.Walls.CubicalCenter
attribute [local instance] Electric.Combing.toGroup
variable {G T I : Type} [GroupLaw G] {ev : T → G}

theorem finite_exclusions (m : Marking ev) (P : Subgroup G) (B : Nat) :
    ∃ s : Finset P, 1 ∉ s ∧ ∀ h : P, h≠1 → m.norm.len (h:G) ≤ B → h∈s := by
  classical
  let asMember (x : G) : Option P := if hx : x∈P then some ⟨x,hx⟩ else none
  let s := ((MullerSchupp.Treewidth.finiteBall m 1 B).filterMap asMember).toFinset
  refine ⟨s.erase 1,Finset.notMem_erase _ _,?_⟩
  intro h ne bound
  have dist : MullerSchupp.CenterGeometry.dist m.norm 1 (h:G) ≤ B := by
    have eq : MullerSchupp.CenterGeometry.dist m.norm 1 ((1:G)*(h:G))=m.norm.len (h:G) :=
      MullerSchupp.CenterGeometry.dist_offset m.norm 1 (h:G)
    simpa only [one_mul] using eq.le.trans bound
  apply Finset.mem_erase.mpr
  exact ⟨ne,List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨h.val,
    MullerSchupp.Treewidth.contains_ball m 1 h.val B dist,by simp [asMember,h.property]⟩)⟩

theorem separated_fillings_from_covers (m : Marking ev) (C : Nat) (hyp : Rips.FourPoint (wordDistance m) C)
    (H : I → Subgroup G) [DecidableEq (Coset H)] (qc : ∀ i, ∃ Q, IsQuasiconvex m (H i) Q)
    (covers : ∀ i, FiniteTorsionCovers (H i)) (F : Family H) (K : ∀ i, Subgroup (H i)) [∀ i, (K i).FiniteIndex]
    (avoid : ∀ c : F.configs, Finset (setwise G c.val)) (outside : ∀ c, 1 ∉ avoid c) (L extra : Nat) :
    ∃f : Filling F K avoid, FillingWords.Deep m (fun c => (f.N c).toSubgroup) extra ∧ (∀c : F.configs,
      ((QuotientGroup.mk' f.kernel).comp (setwise G c.val).subtype).ker=(f.N c).toSubgroup) ∧
      Set.InjOn (QuotientGroup.mk' f.kernel) {g | m.norm.len g ≤ L} := by
  classical
  let P (c : F.configs) := setwise G c.val
  have existsQ (c) : ∃ Q, IsQuasiconvex m (P c) Q := by
    exact setwise_convex m C hyp H qc c.val
  choose q close using existsQ
  let Q := Finset.univ.sup q
  have uniform (i) : IsQuasiconvex m (P i) Q := by
    intro a h0 h1 j hj
    obtain ⟨v,hv,near⟩ := close i a h0 h1 j hj
    exact ⟨v,hv,near.trans (Finset.le_sup (f:=q) (Finset.mem_univ i))⟩
  obtain ⟨D,safe⟩ := FillingWords.long_injective C Q hyp uniform (by
    intro c d g big
    obtain ⟨same,member⟩ := F.almost_malnormal c.val c.property d.val d.property g big
    exact ⟨Subtype.ext same.symm,member⟩)
  let B := max extra (D*(6+(L+L)))
  choose short ne within using fun c => finite_exclusions m (P c) B
  let allBad (c : F.configs) := avoid c ∪ short c
  obtain ⟨chosen⟩ := long_fillings_from_covers H covers F K allBad
    (fun c => by simpa [allBad] using And.intro (outside c) (ne c))
  let f : Filling F K avoid := ⟨chosen.N,fun c x hx => chosen.away c x (Finset.mem_union_left _ hx),
    chosen.torsionfree,chosen.incident⟩
  let N (c : F.configs) := (f.N c).toSubgroup
  have deep : FillingWords.Deep m N B := by
    intro c h hn
    by_contra! small
    apply chosen.away c h.val (Finset.mem_union_right _ (within c h.val (fun eq => hn (Subtype.ext eq)) small)) h.property
  have normal (c) : (N c).Normal := (f.N c).isNormal'
  have rel : FillingWords.relations P N=f.relations := by
    ext x
    exact ⟨fun ⟨c,h,e⟩ => ⟨c,h.val,h.property,e⟩,fun ⟨c,h,mem,e⟩ => ⟨c,⟨h,mem⟩,e⟩⟩
  obtain ⟨per,ball⟩ := safe (L+L) normal (deep.mono (Nat.le_max_right ..))
  rw [rel] at per ball
  refine ⟨f,deep.mono (Nat.le_max_left ..),?_,?_⟩
  · intro c
    ext x
    exact (QuotientGroup.eq_one_iff x.val).trans (per c x)
  · intro x hx y hy eq
    have same : x⁻¹*y∈f.kernel := QuotientGroup.eq.mp eq
    have bound : m.norm.len (x⁻¹*y)≤L+L := (m.norm.mult x⁻¹ y).trans
      (Nat.add_le_add ((m.norm.inverse x).le.trans hx) hy)
    exact (inv_mul_eq_one.mp (ball _ same bound))

theorem separated_fillings_with_depth (m : Marking ev) (C : Nat) (hyp : Rips.FourPoint (wordDistance m) C)
    (H : I → Subgroup G) [DecidableEq (Coset H)] (qc : ∀ i, ∃ Q, IsQuasiconvex m (H i) Q)
    (vf : ∀ i, FreeSub (H i)) (F : Family H) (K : ∀ i, Subgroup (H i)) [∀ i, (K i).FiniteIndex]
    (avoid : ∀ c : F.configs, Finset (setwise G c.val)) (outside : ∀ c, 1 ∉ avoid c) (L extra : Nat) :
    ∃f : Filling F K avoid, FillingWords.Deep m (fun c => (f.N c).toSubgroup) extra ∧ (∀c : F.configs,
      ((QuotientGroup.mk' f.kernel).comp (setwise G c.val).subtype).ker=(f.N c).toSubgroup) ∧
      Set.InjOn (QuotientGroup.mk' f.kernel) {g | m.norm.len g ≤ L} := by
  exact separated_fillings_from_covers m C hyp H qc (fun i=>finite_covers_of_free (vf i)) F K avoid outside L extra

theorem separated_fillings (m : Marking ev) (C : Nat) (hyp : Rips.FourPoint (wordDistance m) C)
    (H : I → Subgroup G) [DecidableEq (Coset H)] (qc : ∀ i, ∃ Q, IsQuasiconvex m (H i) Q)
    (vf : ∀ i, FreeSub (H i)) (F : Family H) (K : ∀ i, Subgroup (H i)) [∀ i, (K i).FiniteIndex]
    (avoid : ∀ c : F.configs, Finset (setwise G c.val)) (outside : ∀ c, 1 ∉ avoid c) (L : Nat) :
    ∃f : Filling F K avoid, (∀c : F.configs,
      ((QuotientGroup.mk' f.kernel).comp (setwise G c.val).subtype).ker=(f.N c).toSubgroup) ∧
      Set.InjOn (QuotientGroup.mk' f.kernel) {g | m.norm.len g ≤ L} := by
  obtain ⟨f,_,per,ball⟩ := separated_fillings_with_depth m C hyp H qc vf F K avoid outside L 0
  exact ⟨f,per,ball⟩

#print axioms separated_fillings
end WellNestedWordProblem.CubicalGeometry.Depth
