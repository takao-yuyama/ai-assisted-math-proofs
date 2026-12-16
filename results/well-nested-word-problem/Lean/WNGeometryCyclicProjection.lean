import WNGeometryNorthSouth

/-! Nearest powers of a peripheral element to adjacent vertices differ
by an ordinarily bounded amount. A deep middle power would otherwise
contradict the four-point inequality and minimality of the first
projection. -/
namespace WellNestedWordProblem.Geometry.RayBoundary
open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.Walls.Product
attribute [local instance] Electric.Combing.toGroup
variable {G T:Type} [GroupLaw G] {ev:T→G}

private theorem bounded_nat_shift (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
    (g:G) (inj:Function.Injective (fun z:Int=>g^z)) (K E:Nat)
    (lengths:∀i j,powerLength m g i+powerLength m g j≤powerLength m g (i+j)+K) :
    ∃B:Nat,∀(x:G) (n:Nat), (∀i:Nat,(wordDistance m).d 1 x≤(wordDistance m).d (g^i) x) →
      (wordDistance m).d (g^n) x≤(wordDistance m).d 1 x+E → powerLength m g n≤B := by
  let O := wordDistance m; let L := powerLength m g
  obtain ⟨N,far⟩ := powers_diverge m inj (E+K+C+1)
  let B := (Finset.range (2*N)).sup L
  refine ⟨B,?_⟩; intro x n closest other
  change L n≤B
  apply Finset.le_sup (f:=L)
  apply Finset.mem_range.mpr
  by_contra! deep
  let j := n-N
  have large : N≤j := by dsimp [j]; omega
  have split : N+j=n := by dsimp [j]; omega
  have step : O.d (g^N) (g^n)=L j := by
    rw [←split,pow_add]; simpa [L,powerLength] using translated m (g^N) 1 (g^j)
  have h:=hyp 1 (g^n) (g^N) x
  change L n+O.d (g^N) x≤max (L N+O.d (g^n) x) (O.d 1 x+O.d (g^N) (g^n))+C at h
  rw [step] at h
  have als:=lengths N j; rw [split] at als
  change L N+L j≤L n+K at als
  have lo:L N≥E+K+C+1 := far _ le_rfl
  have hi:L j≥E+K+C+1 := far _ large
  have foot:O.d 1 x≤O.d (g^N) x := closest N
  change O.d (g^n) x≤O.d 1 x+E at other
  omega

theorem bounded_projection (m:Marking ev) (C:Nat) (hyp:Rips.FourPoint (wordDistance m) C)
    {g:G} (inj:Function.Injective (fun z:Int=>g^z)) (K E:Nat)
    (lengths:∀i j,powerLength m g i+powerLength m g j≤powerLength m g (i+j)+K) :
    ∃B:Nat,∀(x:G) (z:Int), (∀i:Int,(wordDistance m).d 1 x≤(wordDistance m).d (g^i) x) →
      (wordDistance m).d (g^z) x≤(wordDistance m).d 1 x+E → (wordDistance m).d 1 (g^z)≤B := by
  have inv : Function.Injective (fun z:Int=>g⁻¹^z) := by intro i j h; exact inj (by simpa using h)
  have neg (i j:Nat) : powerLength m g⁻¹ i+powerLength m g⁻¹ j≤powerLength m g⁻¹ (i+j)+K := by
    simpa only [power_reverse] using lengths i j
  obtain ⟨B,pos⟩ := bounded_nat_shift m C hyp g inj K E lengths
  obtain ⟨D,back⟩ := bounded_nat_shift m C hyp g⁻¹ inv K E neg
  refine ⟨max B D,?_⟩
  rintro x (n|n) minimal other
  · exact (pos x n (fun i=>by simpa using minimal (i:Int)) other).trans (Nat.le_max_left ..)
  · have foot (i:Nat) : (wordDistance m).d 1 x≤(wordDistance m).d (g⁻¹^i) x := by
      simpa [inv_pow] using minimal (-(i:Int))
    have power : g^(Int.negSucc n)=g⁻¹^(n+1) := by simp [zpow_negSucc,inv_pow]
    rw [power] at other ⊢
    exact (back x (n+1) foot other).trans (Nat.le_max_right ..)

#print axioms bounded_projection
end WellNestedWordProblem.Geometry.RayBoundary
