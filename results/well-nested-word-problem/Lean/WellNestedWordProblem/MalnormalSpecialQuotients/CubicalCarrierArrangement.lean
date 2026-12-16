import WellNestedWordProblem.MalnormalSpecialQuotients.CutChambers
import WellNestedWordProblem.MalnormalSpecialQuotients.ElevationConvex
import WellNestedWordProblem.MalnormalSpecialQuotients.CarrierUnionGeometry

/-! The incidence forest and the quasiconvexity estimate for
the actual parity chambers and translates of peripheral hulls. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.WallChambers
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.Walls WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.CubicalGeometry.Depth
open WellNestedWordProblem.MalnormalSpecialQuotients.Hull WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts
attribute [local instance] Electric.Combing.toGroup
noncomputable section
variable {G T I J:Type} [GroupLaw G] [Fintype I] {ev:T→G} {seeds:List (Set G)}
variable (P:I→Subgroup G) (o:V seeds) (W:J→Set (Set G))
abbrev MaskClass (G J:Type) (t:J→Nat):={s:J→Finset (Set G)//∀i,phase (s i)=t i}

def arrangement (R:I→Nat) (t:J→Nat) (C M:Nat)
    (conn:∀g:G,(dualGraph seeds).Reachable o (translateChoice g o))
    (overlap:∀c d:Coset P,c≠d→OverlapBound (regionDistance o) (elevation P o R c) (elevation P o R d) (0+4*C) M)
    (spread:∀j,uSpread o (W j) (2*allowance C 0 M+3*C)):
    Arrangement (regionDistance o) (MaskClass G J t) (Coset P) C 0 M where
  black a:=chamberSet o W a.val
  red:=elevation P o R
  black_convex a:=chamber_convex o W a.val
  red_convex:=elevation_convex P o conn R
  red_inside:=elevation_points P o conn R
  separated a b ne:=chambers_apart o W _ spread (fun h=>ne (Subtype.ext h)) (fun i=>(a.property i).trans (b.property i).symm)
  overlaps:=overlap

theorem arrangement_geometry (m:Marking ev) (R D:I→Nat) (qc:∀i,IntervalClose (orbit (P i) o) (D i))
    (am:∀i j (r:G),Infinite (P i⊓(P j).map (MulAut.conj r).toMonoidHom:Subgroup G)→i=j∧r∈P i)
    (conn:∀g:G,(dualGraph seeds).Reachable o (translateChoice g o)) (F:Finset (V seeds))
    (cocompact:∀v,(dualGraph seeds).Reachable o v→∃g:G,translateChoice g v∈F)
    (proper:∀r,(ball o r).Finite) (fixed:{g:G|translateChoice g o=o}.Finite)
    (C:Nat) (hyp:Rips.FourPoint (regionDistance o) C):
    ∃S:Nat,∀(W:J→Set (Set G)),(∀j,uSpread o (W j) S)→∀t:J→Nat,
    ∃M:Nat,∃d:Arrangement (regionDistance o) (MaskClass G J t) (Coset P) C 0 M,
      (∀a,d.black a=chamberSet o W a.val) ∧ (∀c,d.red c=elevation P o R c) ∧
      (carrierGraph d).IsAcyclic ∧ ∀v,SetConvex (regionDistance o) (cluster d v) (25*C):=by
  obtain ⟨M,bound⟩:=elevation_overlap P o m R D qc am conn F cocompact proper fixed (0+4*C)
  refine ⟨2*allowance C 0 M+3*C,?_⟩
  intro W spread t
  let d:=arrangement P o W R t C M conn bound spread
  exact ⟨M,d,fun _=>rfl,fun _=>rfl,incidence_forest d (region_geodesic o) hyp,fun v=>by
    simpa only [Nat.zero_add] using cluster_quasiconvex d (region_geodesic o) hyp v⟩

#print axioms arrangement_geometry
end
end WellNestedWordProblem.MalnormalSpecialQuotients.WallChambers
