import WellNestedWordProblem.CubicalGeometry.HeightOneMembership
import WellNestedWordProblem.CubicalGeometry.HeightOneCells

/-! Different vertices of any one original cube remain different in
the quotient. All possible identifications are reduced to finitely
many membership tests in vertex stabilizers. -/
namespace WellNestedWordProblem.Geometry.Walls.CubicalCenter
open WellNestedWordProblem.CubicalGeometry.Depth Classical
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.Quasiconvex
open MullerSchupp.GroupComparisons (GroupLaw)
attribute [local instance] Electric.Combing.toGroup
variable {G T : Type} [GroupLaw G] {seeds : List (Set G)} {ev : T→G}

private theorem cancel_translate (g : G) : Function.Injective (translateChoice (seeds:=seeds) g) := by
  intro a b eq
  simpa [translateChoice_mul] using congrArg (translateChoice g⁻¹) eq

private theorem conjugate_translate (s g : G) (a : Orientation seeds) :
    translateChoice (MulAut.conj s g) (translateChoice s a)=translateChoice s (translateChoice g a) := by
  simp [MulAut.conj_apply,translateChoice_mul,mul_assoc]

theorem corner_test (L : LocalFamily seeds) (a b : Orientation seeds)
    (reach : (dualGraph seeds).Reachable (principal seeds 1) a) :
    ∃(i : L.cells) (g : G),∀{A : Type} [Group A] (π : G→*A),
      (π g∈(pointGroup i.val).map π → g∈pointGroup i.val) →
      ∀n∈π.ker,translateChoice n a=b → a=b := by
  classical
  obtain ⟨t,mem⟩ := L.cover {a} (singleton_good reach)
  let i : L.cells := ⟨_,mem⟩
  have identifies (h : G) : MulAut.conj t h∈pointGroup i.val ↔ translateChoice h a=a := by
    rw [mem_pointGroup]
    change (∀v∈({a} : Finset _).image (translateChoice t),translateChoice (MulAut.conj t h) v=v) ↔ _
    simp only [Finset.image_singleton,Finset.mem_singleton,forall_eq,conjugate_translate,(cancel_translate t).eq_iff]
  by_cases exists_move : ∃h : G,translateChoice h a=b
  · obtain ⟨h,ab⟩ := exists_move
    refine ⟨i,MulAut.conj t h,?_⟩
    intro A _ π test n hn nab
    have fixed : translateChoice (n⁻¹*h) a=a := by
      rw [←translateChoice_mul,ab,←nab,translateChoice_mul]
      simp
    have eq : π n=1 := hn
    have hit := test (by
      refine ⟨MulAut.conj t (n⁻¹*h),(identifies _).mpr fixed,?_⟩
      simp [MulAut.conj_apply,eq])
    exact ((identifies h).mp hit).symm.trans ab
  · refine ⟨i,1,?_⟩
    intro A _ π _ n _ moved
    exact (exists_move ⟨n,moved⟩).elim

def CellsEmbedded (seeds : List (Set G)) (N : Subgroup G) : Prop :=
  ∀c : Finset (Orientation seeds),Good c → ∀a∈c,∀b∈c,∀n∈N,translateChoice n a=b → a=b

theorem height_one_embedding_bounds (m : Marking ev) (C : Nat) (hyp : Rips.FourPoint (wordDistance m) C)
    (L : LocalFamily seeds) (qc : ∀r : L.cells,∃Q,IsQuasiconvex m (pointGroup r.val) Q)
    (vf : ∀r : L.cells,FreeSub (pointGroup r.val)) (F : Family (fun r : L.cells => pointGroup r.val))
    (one : F.depth=1) : ∃r d : Nat,∀{K : ∀i : L.cells,Subgroup (pointGroup i.val)}
      {bad : ∀c : F.configs,Finset (setwise G c.val)} (f : Filling F K bad),
      FillingWords.Deep m (fun c => (f.N c).toSubgroup) d →
      Set.InjOn (QuotientGroup.mk' f.kernel) {x | m.norm.len x≤r} → CellsEmbedded seeds f.kernel := by
  classical
  let J := (i : L.cells) × (i.val × i.val)
  have tests (j : J) := corner_test L j.2.1.val j.2.2.val ((L.good j.1.val j.1.property).2 _ j.2.1.property)
  choose sub elt good using tests
  obtain ⟨r,d,all⟩ := height_one_tests m C hyp qc vf F one sub elt
  refine ⟨r,d,?_⟩
  intro K bad f deep inj c hc a ha b hb n member moved
  obtain ⟨t,mem⟩ := L.cover c hc
  let i : L.cells := ⟨_,mem⟩
  let x : i.val := ⟨translateChoice t a,Finset.mem_image_of_mem _ ha⟩
  let y : i.val := ⟨translateChoice t b,Finset.mem_image_of_mem _ hb⟩
  let j : J := ⟨i,x,y⟩
  let π := QuotientGroup.mk' f.kernel
  apply cancel_translate t
  apply good j π (all f deep inj j) (MulAut.conj t n)
  · rw [QuotientGroup.ker_mk']
    exact Subgroup.Normal.conj_mem inferInstance _ member t
  · exact (conjugate_translate t n a).trans (congrArg _ moved)

#print axioms height_one_embedding_bounds
end WellNestedWordProblem.Geometry.Walls.CubicalCenter
