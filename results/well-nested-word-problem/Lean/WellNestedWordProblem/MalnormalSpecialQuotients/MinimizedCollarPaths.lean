import WellNestedWordProblem.MalnormalSpecialQuotients.ConvexRouteMinimization
import WellNestedWordProblem.MalnormalSpecialQuotients.GateTurnCancellation

/-! A chain of convex pieces with separated turn attachments
has an alternating quasigeodesic route between the chosen
endpoints. The corner bound follows from minimizing its joins. -/
namespace WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts

open WellNestedWordProblem.Geometry WellNestedWordProblem.Geometry.TriangleCore WellNestedWordProblem.MalnormalSpecialQuotients.GateBridge
noncomputable section

variable {V : Type} {D : Distance V}

theorem minimized_route_through_collars
    (δ M n : ℕ) (hyp : Rips.FourPoint D δ) (geo : Geodesic D)
    (U : ℕ→Set V) {x y : V} (first : x∈U 0) (last : y∈U (2*n))
    (convex : ∀ i≤2*n,Convex D (U i)) (gated : ∀ i≤2*n,Gated D (U i))
    (interfaces : ∀ i<2*n,(U i∩U (i+1)).Nonempty)
    (overlap : ∀ i,i+1<n → OverlapBound D (U (2*i+1)) (U (2*(i+1)+1)) (4*δ) M)
    (wide : ∀ i<n,∀ a∈U (2*i)∩U (2*i+1),∀ b∈U (2*i+1)∩U (2*i+2),
      collarTurnThreshold δ (2*δ+1) M≤D.d a b) :
    ∃ R : AlternatingCollarRoute D δ (2*δ+1) M n,
      R.v 0=x ∧ R.v (R.point (2*n+1))=y ∧ (∀ i,R.region i=U (2*i+1)) ∧
        ∀ i≤2*n,R.v (R.point i)∈U i ∧ R.v (R.point (i+1))∈U i := by
  obtain ⟨p,read,_,minimal⟩ := minimizing_joints_through_pieces (D:=D) U (2*n+1) x y
    (routes_through_pieces_exist U (2*n) first last interfaces)
  let q (i : ℕ) := p (min i (2*n+1))
  choose A begin_ end_ length using (fun i : ℕ=>geo (q i) (q (i+1)))
  have joined (i : ℕ) : (A i).last=(A (i+1)).first := (end_ i).trans (begin_ (i+1)).symm
  have q_eq {i : ℕ} (h : i≤2*n+1) : q i=p i := by simp [q,min_eq_left h]
  have beginAt {i : ℕ} (h : i≤2*n) : (A i).first=p i :=
    (begin_ i).trans (q_eq (by omega))
  have endAt {i : ℕ} (h : i≤2*n) : (A i).last=p (i+1) :=
    (end_ i).trans (q_eq (by omega))
  have lenAt {i : ℕ} (h : i≤2*n) : (A i).n=D.d (p i) (p (i+1)) := by
    rw [length i,q_eq (by omega : i≤2*n+1),q_eq (by omega : i+1≤2*n+1)]
  have stays (i : ℕ) (hi : i<n) (j : ℕ) (hj : j≤(A (2*i+1)).n) :
      (A (2*i+1)).v j∈U (2*i+1) := by
    have h : 2*i+1≤2*n := by omega
    have path := read.2.2 (2*i+1) (by omega)
    apply convex (2*i+1) h _ ((beginAt h).symm ▸ path.1) _ ((endAt h).symm ▸ path.2)
    rw [(A (2*i+1)).from_first j hj,(A (2*i+1)).to_last j hj,(A (2*i+1)).endpoints]
    omega
  have corners (i : ℕ) (hi : i<2*n) :
      (A i).n+(A (i+1)).n≤D.d (A i).first (A (i+1)).last+(2*δ+1) := by
    obtain ⟨inside,entry⟩ := read.2.2 i (by omega)
    obtain ⟨exit,outside⟩ := read.2.2 (i+1) (by omega)
    rw [lenAt hi.le,lenAt (by omega : i+1≤2*n),beginAt hi.le,endAt (by omega : i+1≤2*n)]
    exact minimal_gated_join_has_bounded_cancellation δ hyp geo
      (convex i hi.le) (convex (i+1) (by omega)) (gated (i+1) (by omega))
      inside entry exit outside (fun z there=>minimal i (by omega) z there)
  have lengthTurn (i : ℕ) (hi : i<n) : collarTurnThreshold δ (2*δ+1) M≤(A (2*i+1)).n := by
    rw [lenAt (by omega : 2*i+1≤2*n)]
    exact wide i hi _ ⟨(read.2.2 (2*i) (by omega)).2,(read.2.2 (2*i+1) (by omega)).1⟩
      _ ⟨(read.2.2 (2*i+1) (by omega)).2,(read.2.2 (2*i+2) (by omega)).1⟩
  let R := AlternatingCollarRoute.ofArcs δ (2*δ+1) M n A joined (fun i=>U (2*i+1))
    (fun i h=>convex (2*i+1) (by omega)) stays overlap corners lengthTurn
  refine ⟨R,?_,?_,fun _=>rfl,?_⟩
  · change readAlongLegs A (2*n) 0=x
    rw [read_along_leg A joined (2*n) (Nat.zero_le _) (by simp : legBreakpoint A 0≤0) (by omega),
      leg_breakpoint_zero,Nat.sub_zero]
    exact (beginAt (Nat.zero_le _)).trans read.1
  · change readAlongLegs A (2*n) (legBreakpoint A (2*n+1))=y
    rw [read_along_leg A joined (2*n) le_rfl (leg_breakpoint_monotone A (by omega)) le_rfl,
      leg_breakpoint_succ,Nat.add_sub_cancel_left]
    exact (endAt le_rfl).trans read.2.1
  · intro i hi
    have forward : legBreakpoint A i≤legBreakpoint A (i+1) := leg_breakpoint_monotone A (by omega)
    have p₀ : R.v (R.point i)=p i := by
      change readAlongLegs A (2*n) (legBreakpoint A i)=p i
      rw [read_along_leg A joined (2*n) hi le_rfl forward,Nat.sub_self]
      exact beginAt hi
    have p₁ : R.v (R.point (i+1))=p (i+1) := by
      change readAlongLegs A (2*n) (legBreakpoint A (i+1))=p (i+1)
      rw [read_along_leg A joined (2*n) hi forward le_rfl,leg_breakpoint_succ,Nat.add_sub_cancel_left]
      exact endAt hi
    rw [p₀,p₁]
    exact read.2.2 i (by omega)

end
end WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts

#print axioms WellNestedWordProblem.MalnormalSpecialQuotients.Shortcuts.minimized_route_through_collars
