import WNGeometryCrossingSides
import WNGeometryDeepVotes

/-! Dynamical quasiconvexity of an actual pole pair. Only finitely
many of its translates can join two disjoint compact boundary sets. -/
namespace WellNestedWordProblem.Geometry.RayBoundary
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.Walls.Product Set Topology
attribute [local instance] Electric.Combing.toGroup
variable {G T:Type} [GroupLaw G] {ev:T→G}

private theorem reverse_close {V:Type} {D:Distance V} {o:V} {p q:Boundary D o} {k:Nat}
    (h:Close p q k) : Close q p k := by
  obtain ⟨n,far⟩:=h; refine ⟨n,fun i j hi hj=>?_⟩
  have f:=far j i hj hi; unfold SequenceBoundary.Deep at f ⊢; rw [D.symm]; omega

theorem compact_cone {V:Type} {D:Distance V} {o:V} (C:Nat) (hyp:Rips.FourPoint D C)
    {Y U:Set (Boundary D o)} (compact:IsCompact Y) (op:IsOpen U) (sub:Y⊆U) :
    ∃k:Nat,∀u∈Y,∀v,Close u v k → v∈U := by
  classical
  choose j test using (fun x:Y=>op x.val (sub x.property))
  let patch (x:Y):=interior {z | Close x.val z (j x+C)}
  have cover:Y⊆⋃x:Y,patch x := fun u hu=>mem_iUnion.mpr ⟨⟨u,hu⟩,mem_interior_iff_mem_nhds.mpr (cone_nhds C hyp u _)⟩
  obtain ⟨s,covers⟩:=compact.elim_finite_subcover patch (fun _=>isOpen_interior) cover
  refine ⟨s.sup j+C,?_⟩; intro u hu v near
  obtain ⟨x,mem,cl⟩:=mem_iUnion₂.mp (covers hu)
  have lead:Close x.val u (j x+C) := (show u∈{z | Close x.val z (j x+C)} from interior_subset cl)
  exact test x v (both_comp C hyp o _ lead (both_mono (Nat.add_le_add_right (Finset.le_sup mem) C) near))

theorem finitely_many_pole_cosets (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
    {h:G} (inj:Function.Injective (fun z:Int=>h^z)) {p q:Boundary (wordDistance m) (1:G)}
    (pos:Shadows m (repr p) (fun n=>h^n)) (neg:Shadows m (repr q) (fun n=>h⁻¹^n))
    {A B:Set (Boundary (wordDistance m) (1:G))} (ca:IsCompact A) (cb:IsCompact B) (dis:Disjoint A B) :
    {v:Schreier.Vertex h | (boundaryAction m C hyp (Schreier.normal m h v)⁻¹) p∈A ∧
      (boundaryAction m C hyp (Schreier.normal m h v)⁻¹) q∈B}.Finite := by
  classical
  let X:=Boundary (wordDistance m) (1:G); let O:=wordDistance m
  let _ : T2Space X := hausdorff_boundary m C hyp
  have unb:Unbounded m := by intro R; obtain ⟨n,b⟩:=powers_diverge m inj R; exact ⟨h^n,b _ le_rfl⟩
  choose σ near using visual m C hyp unb
  obtain ⟨N,D,compact,inside,deep⟩:=Schreier.compact_directions m C hyp inj pos neg σ (4*C) near
  obtain ⟨k,apart⟩:=compact_cone C hyp compact ((Set.finite_singleton q).insert p).isClosed.isOpen_compl inside
  obtain ⟨j,away⟩:=compact_cone C hyp ca cb.isClosed.isOpen_compl (fun _ hu=>Set.disjoint_left.mp dis hu)
  let R:=N+(j+C)+(2*(k+2*C)+2*(4*C))+(4*C)+2*C
  apply (Schreier.finite_ball m h R).subset; intro v test
  by_contra! far
  let g:=Schreier.normal m h v
  change ¬O.d 1 g≤R at far
  have invmag : O.d 1 g⁻¹=O.d 1 g := by rw [←O.symm g 1]; simpa using (translated m g 1 g⁻¹).symm
  have mag : N≤O.d 1 g := by dsimp [R] at far; omega
  have sd:=deep v mag
  have length:(j+C)+(2*(k+2*C)+2*(4*C))+(4*C)+2*C≤O.d 1 g⁻¹ := by rw [invmag]; dsimp [R] at far; omega
  have lead:O.d ((repr (σ g⁻¹)).pt (O.d 1 g⁻¹)) g⁻¹≤4*C := by rw [O.symm]; exact near _
  have tail:O.d (g⁻¹)⁻¹ ((repr (σ g)).pt (O.d 1 g⁻¹))≤4*C := by rw [inv_inv,invmag]; exact near _
  have adv (w:X) (hw:w∈({p,q}:Set X)) : Close (σ g⁻¹) ((boundaryAction m C hyp g⁻¹) w) (j+C) :=
    direction_after_translation m C hyp _ _ _ g⁻¹ (j+C) k (4*C) (4*C) lead tail length
      (fun bad=>apart _ sd w bad hw)
  exact away _ test.1 _ (both_comp C hyp 1 j (reverse_close (adv p (by simp))) (adv q (by simp))) test.2

#print axioms finitely_many_pole_cosets
end WellNestedWordProblem.Geometry.RayBoundary
