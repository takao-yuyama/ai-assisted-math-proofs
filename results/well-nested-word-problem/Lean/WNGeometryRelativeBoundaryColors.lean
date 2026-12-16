import WNGeometrySubgroupVisual
import WNGeometryBoundaryEnds

/-! Clopen colourings of a compact subset of the boundary have a
uniform Gromov-product threshold. Uniformly tracked subgroup vertices
a bounded distance apart acquire the same colour sufficiently far out. -/
namespace WellNestedWordProblem.Geometry.RayBoundary
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open Set Topology WellNestedWordProblem.Geometry.Quasiconvex
attribute [local instance] Electric.Combing.toGroup
variable {G T:Type} [GroupLaw G] {ev:T→G}
variable (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
local notation "X" => Boundary (wordDistance m) (1:G)

include hyp in
theorem compact_clopen_spacing {S:Set X} (compact:IsCompact S) (U:Set S) (cl:IsClopen U):
    ∃k:Nat,∀p q:S,Close p.val q.val k → (p∈U ↔ q∈U):=by
  classical
  let _ : CompactSpace S:=isCompact_iff_compactSpace.mp compact
  have around (V:Set S) (op:IsOpen V) (p:S) (pv:p∈V):∃n:Nat,∀q:S,Close p.val q.val n → q∈V:=by
    obtain ⟨W,wo,eq⟩:=Topology.IsInducing.subtypeVal.isOpen_iff.mp op
    have inset:p.val∈W:=by change p∈Subtype.val ⁻¹' W; rwa [eq]
    obtain ⟨n,near⟩:=wo _ inset
    exact ⟨n,fun q c=>eq ▸ near q.val c⟩
  have each (p:S):∃n:Nat,∀q:S,Close p.val q.val n → (p∈U ↔ q∈U):=by
    by_cases pu:p∈U
    · obtain ⟨k,n⟩:=around U cl.isOpen p pu
      exact ⟨k,fun q h=>⟨fun _=>n q h,fun _=>pu⟩⟩
    · obtain ⟨k,n⟩:=around Uᶜ cl.isClosed.isOpen_compl p pu
      exact ⟨k,fun q h=>⟨fun v=>(pu v).elim,fun v=>(n q h v).elim⟩⟩
  choose n use_ using each
  let patch (p:S):Set S:=Subtype.val ⁻¹' interior {q:X | Close p.val q (n p+C)}
  have cover:(univ:Set S)⊆⋃p,patch p:=fun p _=>mem_iUnion.mpr ⟨p,mem_interior_iff_mem_nhds.mpr (cone_nhds C hyp p.val _)⟩
  obtain ⟨F,fcover⟩:=isCompact_univ.elim_finite_subcover patch (fun _=>isOpen_interior.preimage continuous_subtype_val) cover
  refine ⟨F.sup n+C,fun p q close=>?_⟩
  obtain ⟨w,wf,mem⟩:=mem_iUnion₂.mp (fcover (mem_univ p))
  have wp:Close w.val p.val (n w+C):=by
    change p.val∈{q:X | Close w.val q (n w+C)}; exact interior_subset mem
  have wq:=both_comp C hyp 1 (n w) wp (both_mono (Nat.add_le_add_right (Finset.le_sup wf) C) close)
  exact (use_ w p (both_mono (Nat.le_add_right ..) wp)).symm.trans (use_ w q wq)

theorem close_near_vertices (x y:G) (p q:X) (D R k:Nat)
    (xy:(wordDistance m).d x y≤D) (nearX:(wordDistance m).d x ((repr p).pt ((wordDistance m).d 1 x))≤R)
    (nearY:(wordDistance m).d y ((repr q).pt ((wordDistance m).d 1 y))≤R)
    (far:k+2*R+2*D≤(wordDistance m).d 1 x):Close p q k:=by
  let O:=wordDistance m; let i:=O.d 1 x; let j:=O.d 1 y; let r:=repr p; let s:=repr q
  change O.d x (r.pt i)≤R at nearX; change O.d y (s.pt j)≤R at nearY; change O.d x y≤D at xy
  have lo:=O.triangle 1 x y; have hi:=O.triangle 1 y x; rw [O.symm y x] at hi
  change j ≤ i+_ at lo; change i ≤ j+_ at hi
  have shift:O.d (s.pt j) (s.pt i)≤D:=by
    rcases le_total i j with le|le
    · rw [O.symm,s.iso _ _ le]; omega
    · rw [s.iso _ _ le]; omega
  have e:=O.triangle (r.pt i) x y; rw [O.symm (r.pt i) x] at e
  have f:=O.triangle (r.pt i) y (s.pt j); have g:=O.triangle (r.pt i) (s.pt j) (s.pt i)
  change k+2*R+2*D ≤ i at far
  exact checkpoint r s i (2*R+2*D) k (by change O.d (r.pt i) (s.pt i)≤_; omega) (by omega)

#print axioms compact_clopen_spacing
#print axioms close_near_vertices
end WellNestedWordProblem.Geometry.RayBoundary
