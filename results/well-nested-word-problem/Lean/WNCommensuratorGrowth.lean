import WNSubgroupProductGrowth
import WNPlaneCommensurator
import WNPlaneDistinctDirections

/-! The common relative polynomial for all commensurators follows from
local virtual cyclicity. Its only remaining language-theoretic assumption
is finiteness of finitely generated torsion groups with this word problem. -/
namespace WellNestedWordProblem.LocalGrowth
open WNPlane MullerSchupp.CheckedPathLanguages
open MullerSchupp.GrammarDifferences (read)
open TreeAdjoiningLanguages.MonoidWordMarking (Marking)
attribute [local instance] projectInstance
variable {G T : Type} [Group G]

theorem vc_of_cover (J : Subgroup G) (xs : List G)
    (model : ∀x, x∈J ↔ Generated xs x) (cover : VirtuallyCyclic (Generated xs)) :
    Group.IsVirtuallyCyclic J := by
  classical
  obtain ⟨z,hz,rs,hrep,all⟩ := cover
  let zz : J := ⟨z,(model z).mpr hz⟩
  let Z := Subgroup.zpowers zz
  let rep (r : rs.toFinset) : J := ⟨r.val,(model _).mpr (hrep _ (List.mem_toFinset.mp r.property))⟩
  let quotient (r : rs.toFinset) : J ⧸ Z := ↑(rep r)⁻¹
  have onto : Function.Surjective quotient := by
    intro q
    let x : J := q.out⁻¹
    obtain ⟨r,hr,n,eq⟩ := all x.val ((model _).mp x.property)
    let rr : rs.toFinset := ⟨r,List.mem_toFinset.mpr hr⟩
    have repr : ∃ t : J, t∈Z ∧ x=t*rep rr := by
      rcases eq with pos|neg
      · refine ⟨zz^n,Subgroup.npow_mem_zpowers _ _,Subtype.ext ?_⟩
        change (x:G)=z^n*r
        change (x:G)=MullerSchupp.ParentCosets.pow z n*r at pos
        simpa only [natPow_project] using pos
      · refine ⟨(zz^n)⁻¹,Z.inv_mem (Subgroup.npow_mem_zpowers _ _),Subtype.ext ?_⟩
        change (x:G)=(z^n)⁻¹*r
        change (x:G)=(MullerSchupp.ParentCosets.pow z n)⁻¹*r at neg
        simpa only [natPow_project] using neg
    obtain ⟨t,ht,eq'⟩ := repr
    have out : q.out=x⁻¹ := by simp [x]
    refine ⟨rr,(show quotient rr=(↑q.out : J⧸Z) from QuotientGroup.eq.mpr ?_).trans (QuotientGroup.out_eq' q)⟩
    change ((rep rr)⁻¹)⁻¹*q.out ∈ Z
    rw [out,eq']
    simpa [mul_assoc] using Z.inv_mem ht
  let _ : Finite (J⧸Z) := Finite.of_surjective quotient onto
  exact ⟨⟨Z,inferInstance,Z.finiteIndex_of_finite_quotient⟩⟩

theorem of_project_local [DecidableEq G] (L : MullerSchupp.ParentCosets.Subgroup G) (H : Subgroup G)
    (agreement : ∀x,x∈H ↔ L.mem x) (loc : LocallyVC L) : LocallyPolynomial H := by
  apply locally_polynomial_of_locally_vc
  intro J sub fg
  obtain ⟨Y,gen⟩ := fg
  let xs := Y.toList
  have model (x : G) : x∈J ↔ Generated xs x := by
    rw [←gen]
    simpa [xs] using WNPlane.closure_iff xs x
  apply vc_of_cover J xs model
  apply loc
  intro x hx
  exact (agreement x).mp (sub ((model x).mpr (.letter hx)))

theorem commensurator_relative_of_torsion (tf : TorsionFiniteWP) {ev : T→G} (m : Marking ev)
    (wp : WellNestedMCFG.IsWellNestedMCFL {w | read ev w=1}) {S : Set G} (sf : S.Finite)
    {z : G} (inf : MullerSchupp.ParentCosets.InfiniteOrder z) :
    RelativePolynomial S (WNPlane.ShortCoset.commensuratorSubgroup z) := by
  classical
  exact relative_of_local m wp sf (of_project_local (MullerSchupp.ParentCosets.commensurator z) _ (by intro; rfl)
    (locally_vc_commensurator_of_torsion tf m wp z inf))

#print axioms commensurator_relative_of_torsion
end WellNestedWordProblem.LocalGrowth
