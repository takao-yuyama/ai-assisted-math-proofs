import WNBoundaryPointwiseDetour
namespace WellNestedWordProblem.Geometry.RayBoundary
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
attribute [local instance] Electric.Combing.toGroup
variable {G T:Type} [GroupLaw G] {ev:T→G}

theorem centered_detour (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
    (unb:Unbounded m) (ends:OneEnded ev) (c z:G) (eq:(wordDistance m).d c 1=(wordDistance m).d c z) :
    ∃L,BoundedAnnularPath (wordDistance m) c 1 z (4*C) L := by
  let O := wordDistance m
  have move (g x y:G) : O.d (g*x) (g*y)=O.d x y := MullerSchupp.CenterGeometry.dist_translate m.norm _ _ _
  have l := move c⁻¹ c (1:G)
  have r := move c⁻¹ c z
  rw [inv_mul_cancel,mul_one] at l
  rw [inv_mul_cancel] at r
  obtain ⟨L,path⟩ := pointwise_detour m C hyp unb ends c⁻¹ (c⁻¹*z) _ l (r.trans eq.symm)
  exact ⟨L,by simpa using annular_translate m c _ _ _ path⟩

theorem escaping_centers (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
    (unb:Unbounded m) (ends:OneEnded ev) (fails:¬AnnularPaths (wordDistance m) 1 (4*C)) :
    ∃(z:G) (c:Nat→G),∀k,k≤(wordDistance m).d 1 (c k) ∧
      (wordDistance m).d (c k) 1=(wordDistance m).d (c k) z ∧
      ¬BoundedAnnularPath (wordDistance m) (c k) 1 z (4*C) k := by
  classical
  let O := wordDistance m
  obtain ⟨z,centers,bad⟩ := bad_annuli m (4*C) fails
  have lengths (c:G) : ∃L:Nat,O.d c 1=O.d c z → BoundedAnnularPath O c 1 z (4*C) L := by
    by_cases e:O.d c 1=O.d c z
    · obtain ⟨L,hit⟩ := centered_detour m C hyp unb ends c z e
      exact ⟨L,fun _=>hit⟩
    · exact ⟨0,fun h=>False.elim (e h)⟩
  choose budget detour using lengths
  let B (k:Nat) := (MullerSchupp.Treewidth.finiteBall m 1 k).toFinset
  let n (k:Nat) := (B k).sup budget+k+1
  refine ⟨z,fun k=>centers (n k),?_⟩
  intro k
  obtain ⟨eq,forbid⟩ := bad (n k)
  refine ⟨?_,eq,?_⟩
  · by_contra! small
    have mem : centers (n k)∈B k := List.mem_toFinset.mpr (MullerSchupp.Treewidth.contains_ball m 1 _ k small.le)
    have le := Finset.le_sup (f:=budget) mem
    obtain ⟨w,t,f,l,cap,out,step⟩ := detour _ eq
    apply forbid
    exact ⟨w,t,f,l,cap.trans (le.trans (by dsimp [n]; omega)),out,step⟩
  · rintro ⟨w,t,f,l,cap,out,step⟩
    apply forbid
    exact ⟨w,t,f,l,cap.trans (by dsimp [n]; omega),out,step⟩

end WellNestedWordProblem.Geometry.RayBoundary
#print axioms WellNestedWordProblem.Geometry.RayBoundary.escaping_centers
