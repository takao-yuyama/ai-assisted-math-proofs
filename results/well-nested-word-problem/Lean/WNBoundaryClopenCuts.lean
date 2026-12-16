import WNGeometryBoundaryEnds
import Mathlib.Topology.Separation.Profinite

/-! Uniform finite-cut witnesses for pairs of separated directions in the
ordinary boundary. The bounds are chosen before the geodesic line. -/
namespace WellNestedWordProblem.Geometry.RayBoundary
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.SequenceBoundary Set Topology
open MullerSchupp.GroupComparisons (GroupLaw)
attribute [local instance] Electric.Combing.toGroup
variable {G T:Type} [GroupLaw G] {ev:T→G}

private theorem swap_close {X:Type} {D:Distance X} {o:X} {p q:Boundary D o} {k:Nat} (h:Close p q k) : Close q p k := by
  obtain ⟨N,hN⟩ := h
  refine ⟨N,fun i j hi hj=>?_⟩
  have h := hN j i hj hi
  unfold Deep at h ⊢
  rw [D.symm ((repr q).pt i) ((repr p).pt j),Nat.add_comm (D.d o ((repr q).pt i))]
  exact h

theorem uniform_clopen_cuts (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
    [TotallyDisconnectedSpace (Boundary (wordDistance m) (1:G))] (L:Nat) :
    ∃K:Nat,∀p q:Boundary (wordDistance m) (1:G),¬ Close p q L →
      ∃U:Set (Boundary (wordDistance m) (1:G)), p∈U ∧ q∉U ∧ ∀x y,Close x y K → (x∈U ↔ y∈U) := by
  classical
  let X := Boundary (wordDistance m) (1:G)
  let _ : CompactSpace X := compact_boundary m C hyp
  let _ : T2Space X := hausdorff_boundary m C hyp
  have neigh (p:X) : ∃U:Set X,IsClopen U ∧ p∈U ∧ U⊆{q | Close p q (L+C)} :=
    isTopologicalBasis_isClopen.mem_nhds_iff.mp (cone_nhds C hyp p _)
  choose U clopen atU small using neigh
  obtain ⟨s,covers⟩ := isCompact_univ.elim_finite_subcover U (fun p=>(clopen p).isOpen)
    (show (univ:Set X)⊆⋃p,U p from fun p _=>mem_iUnion.mpr ⟨p,atU p⟩)
  choose depth uniform using fun p=>uniform_partition m C hyp (U p) (clopen p)
  refine ⟨s.sup depth,?_⟩
  intro p q apart
  obtain ⟨a,ha,hp⟩ := mem_iUnion₂.mp (covers (mem_univ p))
  refine ⟨U a,hp,fun hq=>apart (both_comp C hyp 1 L (swap_close (small a hp)) (small a hq)),?_⟩
  exact fun x y close=>uniform a x y (both_mono (Finset.le_sup ha) close)

theorem opposite_not_close {X:Type} {D:Distance X} {o:X} (C:Nat) (hyp:Rips.FourPoint D C)
    (r s:Ray D o) (opp:∀n,D.d (r.pt n) (s.pt n)=n+n) : ¬Close (point r) (point s) (2*C+1) := by
  rintro ⟨N,deep⟩
  have dr := uniform_same C hyp r (repr (point r)) (Quotient.exact (s:=equivalence D o) (point_repr _).symm) N
  have ds := uniform_same C hyp s (repr (point s)) (Quotient.exact (s:=equivalence D o) (point_repr _).symm) N
  have h := deep N N le_rfl le_rfl
  unfold Deep at h
  rw [(repr (point r)).rad,(repr (point s)).rad] at h
  have l := D.triangle (r.pt N) ((repr (point r)).pt N) ((repr (point s)).pt N)
  have t := D.triangle (r.pt N) ((repr (point s)).pt N) (s.pt N)
  rw [D.symm ((repr (point s)).pt N) (s.pt N),opp] at t
  omega

end WellNestedWordProblem.Geometry.RayBoundary
#print axioms WellNestedWordProblem.Geometry.RayBoundary.uniform_clopen_cuts
