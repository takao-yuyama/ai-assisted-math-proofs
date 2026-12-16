import WNGeometryQuasiconvexTransport
import WNGeometryOppositePole

/-! Geodesics to the powers of an infinite-order element produce a ray
of uniformly bounded displacement. Two distant, identically labelled
checkpoints on the ray give a commuting translation with small
cancellation at the turn between two of its translates. -/
namespace WellNestedWordProblem.Geometry.RayBoundary

open MullerSchupp.GroupComparisons (GroupLaw)
open MullerSchupp.CenterGeometry (Marking)
open WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.Geometry.Quasiconvex WellNestedWordProblem.Geometry.Walls WellNestedWordProblem.Geometry.Walls.Product
attribute [local instance] Electric.Combing.toGroup

private theorem synchronous_arcs {V : Type} {D : Distance V} {C : ℕ} (hyp : Rips.FourPoint D C)
    (a b : Arc D) (length : a.n = b.n) (R : ℕ)
    (start : D.d a.first b.first ≤ R) (finish : D.d a.last b.last ≤ R)
    (i : ℕ) (hi : i ≤ a.n) :
    D.d (a.v i) (b.v i) ≤ 2*R+C := by
  have hb : i ≤ b.n := length ▸ hi
  have p := D.triangle (a.v i) a.first b.first
  rw [D.symm (a.v i) a.first,a.from_first i hi] at p
  have q := D.triangle (a.v i) a.last b.last
  rw [a.to_last i hi,length] at q
  have four := hyp (a.v i) (b.v i) b.first b.last
  rw [b.endpoints,b.to_last i hb,b.from_first i hb] at four
  omega

variable {G T : Type} [GroupLaw G] {ev : T → G}

private theorem ray_of_bounded_displacement (m : Marking ev) (C : ℕ) (hyp : Rips.FourPoint (wordDistance m) C)
    {g : G} (injective : Function.Injective (fun k : ℤ => g^k)) :
    ∃ r : Ray (wordDistance m) (1 : G), ∀ i,
      (wordDistance m).d (r.pt i) (g*r.pt i) ≤ 2*(wordDistance m).d 1 g+C := by
  let D := wordDistance m
  have long (n : ℕ) : ∃ k : ℕ, n ≤ D.d 1 (g^k) := by
    obtain ⟨k,far⟩ := powers_diverge m injective n
    exact ⟨k,far k le_rfl⟩
  choose k far using long
  choose a start finish length using (fun n => OrdinaryHyperbolicity.geodesic m (1:G) (g^(k n)))
  obtain ⟨point,first,iso,arrive⟩ := radial_limit m a start (fun n => (length n) ▸ far n)
  refine ⟨⟨point,first,iso⟩,?_⟩
  intro i
  obtain ⟨n,_,hi,here⟩ := arrive i 0
  let b := translateArc m g (a n)
  have beginNear : D.d (a n).first b.first ≤ D.d 1 g := by
    change D.d (a n).first (g*(a n).first) ≤ D.d 1 g
    simp [start n]
  have endNear : D.d (a n).last b.last ≤ D.d 1 g := by
    change D.d (a n).last (g*(a n).last) ≤ D.d 1 g
    rw [finish n,← pow_succ',pow_succ]
    simpa using (translated m (g^(k n)) 1 g).le
  have bound := synchronous_arcs hyp (a n) b rfl (D.d 1 g) beginNear endNear i hi
  change D.d ((a n).v i) (g*(a n).v i) ≤ _ at bound
  rwa [here] at bound

/-- An infinite-order element commutes with a translation whose length
at a suitable basepoint is large and whose consecutive links have
bounded cancellation. -/
theorem exists_commuting_long_corner (m : Marking ev) (C : ℕ) (hyp : Rips.FourPoint (wordDistance m) C)
    {g : G} (injective : Function.Injective (fun k : ℤ => g^k)) :
    ∃ h x : G, Commute g h ∧ 5*C < 2*(wordDistance m).d x (h*x) ∧
      2*(wordDistance m).d x (h*x) ≤ (wordDistance m).d x (h*(h*x))+C := by
  classical
  let D := wordDistance m
  obtain ⟨r,bounded⟩ := ray_of_bounded_displacement m C hyp injective
  let step := C+1
  let spacing := 3*C+2
  let conjugate (i : ℕ) := (r.pt i)⁻¹*g*r.pt i
  let segment (i : ℕ) := (r.pt i)⁻¹*r.pt (i+step)
  let R := 2*D.d 1 g+C
  let box := MullerSchupp.Treewidth.finiteBall m 1 R
  let ball := MullerSchupp.Treewidth.finiteBall m 1 step
  have conjugate_mem (i : ℕ) : conjugate i ∈ box := by
    apply MullerSchupp.Treewidth.contains_ball
    change D.d 1 (conjugate i) ≤ R
    simpa [conjugate,mul_assoc] using ((translated m (r.pt i)⁻¹ (r.pt i) (g*r.pt i)).le.trans (bounded i))
  have segment_mem (i : ℕ) : segment i ∈ ball := by
    apply MullerSchupp.Treewidth.contains_ball
    change D.d 1 (segment i) ≤ step
    have eq := (translated m (r.pt i)⁻¹ (r.pt i) (r.pt (i+step))).trans (r.iso i (i+step) (Nat.le_add_right ..))
    simpa [segment] using eq.le
  let label (k : ℕ) : {v : G // v ∈ box} × {v : G // v ∈ ball} :=
    (⟨conjugate (k*spacing),conjugate_mem _⟩,⟨segment (k*spacing),segment_mem _⟩)
  have noninjective : ¬ Function.Injective label := fun hi => Finite.false (Finite.of_injective label hi)
  have far : ∃ i j : ℕ, i+spacing ≤ j ∧ conjugate i = conjugate j ∧ segment i = segment j := by
    unfold Function.Injective at noninjective
    push Not at noninjective
    obtain ⟨k,l,same,ne⟩ := noninjective
    have arrange {k l : ℕ} (order : k < l) (same : label k = label l) :
        ∃ i j : ℕ, i+spacing ≤ j ∧ conjugate i = conjugate j ∧ segment i = segment j := by
      have room := Nat.mul_le_mul_right spacing (Nat.succ_le_of_lt order)
      rw [Nat.succ_mul] at room
      exact ⟨k*spacing,l*spacing,room,congrArg (fun v => v.1.val) same,congrArg (fun v => v.2.val) same⟩
    rcases lt_or_gt_of_ne ne with less | more
    · exact arrange less same
    · exact arrange more same.symm
  obtain ⟨i,j,late,conj,seg⟩ := far
  let x := r.pt i
  let y := r.pt j
  let h := y*x⁻¹
  have commutes : Commute g h := by
    change x⁻¹*g*x = y⁻¹*g*y at conj
    change g*h=h*g
    calc
      g*h = y*(y⁻¹*g*y)*x⁻¹ := by dsimp [h]; group
      _ = y*(x⁻¹*g*x)*x⁻¹ := by rw [conj]
      _ = h*g := by dsimp [h]; group
  have hx : h*x = y := by simp [h]
  have next : h*r.pt (i+step) = r.pt (j+step) := by
    change x⁻¹*r.pt (i+step) = y⁻¹*r.pt (j+step) at seg
    calc
      h*r.pt (i+step) = y*(x⁻¹*r.pt (i+step)) := by simp [h,mul_assoc]
      _ = r.pt (j+step) := by rw [seg,mul_inv_cancel_left]
  have ij : i ≤ j := (Nat.le_add_right ..).trans late
  have room : i+step ≤ j := by dsimp [step,spacing] at *; omega
  have first : D.d x (h*x) = j-i := by rw [hx]; exact r.iso i j ij
  have second : D.d (h*x) (h*(h*x)) = j-i := (translated m h x (h*x)).trans first
  have a : D.d x (r.pt (j+step)) = j+step-i := r.iso _ _ (ij.trans (Nat.le_add_right ..))
  have b : D.d (h*x) (r.pt (j+step)) = step := by
    rw [hx,r.iso j (j+step) (Nat.le_add_right ..),Nat.add_sub_cancel_left]
  have c : D.d (r.pt (j+step)) (h*(h*x)) = j-(i+step) := by
    rw [← next,hx]
    exact (translated m h _ _).trans (r.iso _ _ room)
  refine ⟨h,x,commutes,?_⟩
  have four := hyp x (r.pt (j+step)) (h*x) (h*(h*x))
  rw [a,second,c,b,first] at four
  rw [first]
  dsimp [step,spacing] at *
  omega

#print axioms exists_commuting_long_corner
end WellNestedWordProblem.Geometry.RayBoundary
