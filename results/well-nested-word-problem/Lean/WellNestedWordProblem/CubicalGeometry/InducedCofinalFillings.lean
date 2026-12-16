import WellNestedWordProblem.CubicalGeometry.InducedKernelConstraints
import WellNestedWordProblem.CubicalGeometry.FiniteTorsionCovers
import WellNestedWordProblem.CubicalGeometry.FillingSeparated

/-! Coherent refinements of all prescribed covers of the induced
peripheral subgroups are compatible with an arbitrarily deep
ambient filling. -/
namespace WellNestedWordProblem.CubicalGeometry.Depth.Incidence
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.Walls.CubicalCenter
attribute [local instance] Electric.Combing.toGroup
variable {G I T : Type} [GroupLaw G] [Fintype I] {ev:T→G} {H:I→Subgroup G} [DecidableEq (Coset H)]

theorem cofinal (m:Marking ev) (covers:∀i,FiniteTorsionCovers (H i)) (F:Family H)
    (K:(i:I)→Subgroup (H i)) [∀i,(K i).FiniteIndex]
    (bad:(c:F.configs)→Finset (setwise G c.val)) (avoid:∀c,1∉bad c)
    (U:(i:I)→(a:Incidence F i)→Subgroup a.peripheral) [∀i a,(U i a).FiniteIndex] (d:Nat) :
    ∃f:Filling F K bad,FillingWords.Deep m (fun c=>(f.N c).toSubgroup) d ∧ ∀i (a:Incidence F i),a.kernel f≤U i a := by
  classical
  choose cut ne keep using fun c:F.configs => finite_exclusions m (setwise G c.val) d
  let allBad (c:F.configs) := bad c ∪ cut c
  obtain ⟨p⟩ := long_fillings_from_covers H covers F K allBad
    (fun c => by simpa [allBad] using And.intro (avoid c) (ne c))
  let f : Filling F K bad := ⟨p.N,fun c x hx=>p.away c x (Finset.mem_union_left _ hx),p.torsionfree,p.incident⟩
  obtain ⟨g,refines,works⟩ := simultaneous f U
  refine ⟨g,?_,works⟩
  intro c n nonzero
  by_contra! small
  exact p.away c n.val (Finset.mem_union_right _ (keep c _ (fun e=>nonzero (Subtype.ext e)) small)) (refines c n.property)

#print axioms cofinal
end WellNestedWordProblem.CubicalGeometry.Depth.Incidence
