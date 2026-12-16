import WellNestedWordProblem.MalnormalSpecialQuotients.FiniteWallSpread
import WellNestedWordProblem.MalnormalSpecialQuotients.CubicalCarrierArrangement

/-! A single finite normal cover produces the required spacing
for every colour of lifted walls and every parity pattern. The
black chambers are actual simultaneous wall choices and the red
carriers are the convex hulls of peripheral orbits. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.WallChambers
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Walls WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.CubicalGeometry.Depth WellNestedWordProblem.MalnormalSpecialQuotients.Hull WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts
attribute [local instance] Electric.Combing.toGroup
noncomputable section
variable {G T I J:Type} [GroupLaw G] [Fintype I] [Fintype J] {ev:T→G} {seeds:List (Set G)}
abbrev Colors (J:Type) (K:FiniteIndexNormalSubgroup G):=J×(G⧸K.toSubgroup)
def coveringColors (U:J→Set G) (K:FiniteIndexNormalSubgroup G) (c:Colors J K):Set (Set G):=color K c.2.out (U c.1)

theorem finite_arrangement (m:Marking ev) (P:I→Subgroup G) (o:V seeds) (U:J→Set G)
    (closed:∀j,Separates (orientedStab (U j))) (R D:I→Nat) (qc:∀i,IntervalClose (orbit (P i) o) (D i))
    (am:∀i j (r:G),Infinite (P i⊓(P j).map (MulAut.conj r).toMonoidHom:Subgroup G)→i=j∧r∈P i)
    (conn:∀g:G,(dualGraph seeds).Reachable o (translateChoice g o)) (F:Finset (V seeds))
    (cocompact:∀v,(dualGraph seeds).Reachable o v→∃g:G,translateChoice g v∈F)
    (proper:∀r,(ball o r).Finite) (fixed:{g:G|translateChoice g o=o}.Finite)
    (C:Nat) (hyp:Rips.FourPoint (regionDistance o) C) (given:FiniteIndexNormalSubgroup G):
    ∃K:FiniteIndexNormalSubgroup G,K.toSubgroup≤given.toSubgroup ∧
    ∀(T:Set (Colors J K)) (t:T→Nat),∃M:Nat,∃d:Arrangement (regionDistance o) (MaskClass G T t) (Coset P) C 0 M,
      (∀a,d.black a=chamberSet o (fun i:T=>coveringColors U K i.val) a.val) ∧
      (∀c,d.red c=elevation P o R c) ∧ (carrierGraph d).IsAcyclic ∧
      ∀v,SetConvex (regionDistance o) (cluster d v) (25*C):=by
  obtain ⟨M,bound⟩:=elevation_overlap P o m R D qc am conn F cocompact proper fixed (0+4*C)
  obtain ⟨K,sub,spread⟩:=spread_refinement o conn m U closed F cocompact proper fixed (2*allowance C 0 M+3*C) given
  refine ⟨K,sub,?_⟩
  intro T t
  let d:=arrangement P o (fun i:T=>coveringColors U K i.val) R t C M conn bound
      (fun i=>spread i.val.1 i.val.2.out)
  exact ⟨M,d,fun _=>rfl,fun _=>rfl,incidence_forest d (region_geodesic o) hyp,
    fun v=>by simpa only [Nat.zero_add] using cluster_quasiconvex d (region_geodesic o) hyp v⟩

#print axioms finite_arrangement
end
end WellNestedWordProblem.MalnormalSpecialQuotients.WallChambers
