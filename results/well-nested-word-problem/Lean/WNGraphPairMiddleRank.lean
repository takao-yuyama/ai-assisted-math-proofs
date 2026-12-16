import WNSurfaceGraphIntermediateGraph
import WNGraphPairRealization
namespace WellNestedWordProblem.GraphPair.SplitPattern
variable {S E T:Type} (B:SplitPattern S E T)
abbrev PositiveGerms (s:S):={e:E // Socket (fun p:Piece B.next B.dir=>p.val.1) B.next B.dir (B.core s) (e,true)}

def middleEdgesByStar (x:S→ℕ) : B.MiddleEdge x ≃ Σs:S,Fin (x s) × B.PositiveGerms s where
  toFun h:=⟨h.2.val.1,h.2.val.2,h.1,h.2.property⟩
  invFun h:=⟨h.2.2.val,⟨⟨h.1,h.2.1⟩,h.2.2.property⟩⟩
  left_inv _:=rfl
  right_inv _:=rfl

variable [Fintype S] [Fintype E] [Fintype T]
noncomputable def middleWeight (s:S):ℚ:=(Nat.card (B.PositiveGerms s):ℚ)-1
omit [Fintype T] in
theorem middle_count (x:S→ℕ) : rationalTotal B.middleWeight x=(Nat.card (B.MiddleEdge x):ℚ)-Nat.card (Vertices x) := by
  classical
  rw [Nat.card_congr (B.middleEdgesByStar x)]
  change _=(Nat.card (Σs:S,Fin (x s) × B.PositiveGerms s):ℚ)-Nat.card ((s:S)×Fin (x s))
  simp [rationalTotal,middleWeight,Nat.cast_sum,Nat.cast_mul,mul_sub,Finset.sum_sub_distrib]

theorem maximal_middle (base:T) (nonempty:∀s:S,(B.core s).val.1.Nonempty)
    (s:S) (full:∀t:T,t∈(B.core s).val.1) (same:∀d,B.neighbor s d=B.core s) :
    ∃(w:S→ℕ) (_:Gluing B.ordinary.table w) (n:ℕ),0<n ∧ (∀t,Nat.card (B.ordinary.Occupied w t)=n) ∧
      ∀(x:S→ℕ) (_:Gluing B.ordinary.table x) (d:ℕ),0<d → (∀t,Nat.card (B.ordinary.Occupied x t)=d) →
        ((Nat.card (B.MiddleEdge x):ℚ)-Nat.card (Vertices x))/d≤((Nat.card (B.MiddleEdge w):ℚ)-Nat.card (Vertices w))/n := by
  classical
  let P:=B.ordinary
  have hits (j:S):∃t:T,0<P.table.turns j t:=by
    obtain ⟨t,ht⟩:=nonempty j
    exact ⟨t,by simp [P,ordinary,Pattern.table,ht]⟩
  have counts (x:S→ℕ) (t:T) : Fintype.card (Incidences x (fun j=>P.table.turns j t))=Nat.card (P.Occupied x t) := by
    rw [←Nat.card_congr (P.incidencesEquivOccupied x t),Nat.card_eq_fintype_card]
  obtain ⟨w,g,n,hn,deg,wins⟩:=maximal_gluing P.table base B.middleWeight hits (P.rose_seed base s full same)
  exact ⟨w,g,n,hn,fun t=>(counts w t).symm.trans (deg t),fun x gx d hd dx=>by
    simpa only [B.middle_count] using wins x gx d hd (fun t=>(counts x t).trans (dx t))⟩

#print axioms maximal_middle
end WellNestedWordProblem.GraphPair.SplitPattern
