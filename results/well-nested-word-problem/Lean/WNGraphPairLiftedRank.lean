import WNGraphPairLiftedGraph
namespace WellNestedWordProblem.GraphPair
variable {S E T:Type} {next:Equiv.Perm T} {dir:T→Direction E}

theorem block_socket (a:Piece next dir) {d:Direction E} (u:BlockMatch.Blocks a d) :
    Socket (fun p:Piece next dir=>p.val.1) next dir a d := by
  obtain ⟨⟨⟨t,b⟩,hu⟩,gd⟩:=u
  cases b with
  | true => exact ⟨t,Or.inl ⟨hu.1,gd⟩⟩
  | false => exact ⟨next.symm t,Or.inr ⟨by simpa using hu.1,gd⟩⟩

namespace SplitPattern
variable (B:SplitPattern S E T)

def byStarEdges (x:S→ℕ) : B.Edge x ≃ Σs:S,Fin (x s) × (Σe:E,BlockMatch.Blocks (B.core s) (e,true)) where
  toFun h := ⟨h.2.1.val.1,h.2.1.val.2,h.1,h.2.2⟩
  invFun h := ⟨h.2.2.1,⟨⟨h.1,h.2.1⟩,block_socket _ h.2.2.2⟩,h.2.2.2⟩
  left_inv := fun _=>rfl
  right_inv := fun _=>rfl

def byStarVertices (x:S→ℕ) : B.V x ≃ Σs:S,Fin (x s) × Piece.Sites (B.core s) where
  toFun h := ⟨h.1.1,h.1.2,h.2⟩
  invFun h := ⟨⟨h.1,h.2.1⟩,h.2.2⟩
  left_inv := fun _=>rfl
  right_inv := fun _=>rfl

variable [Fintype S] [Fintype E] [Fintype T]

noncomputable def rankWeight (s:S) : ℚ := (Nat.card (Σe:E,BlockMatch.Blocks (B.core s) (e,true)):ℚ)-Nat.card (Piece.Sites (B.core s))

theorem rank_count (x:S→ℕ) :
    rationalTotal B.rankWeight x=(Nat.card (B.Edge x):ℚ)-Nat.card (B.V x) := by
  rw [Nat.card_congr (B.byStarEdges x),Nat.card_congr (B.byStarVertices x),
    Nat.card_sigma,Nat.card_sigma]
  simp [rationalTotal,rankWeight,Nat.card_prod,Nat.cast_sum,Nat.cast_mul,mul_sub,Finset.sum_sub_distrib]

/-- Maximum normalized negative Euler characteristic of actual
source graphs. Every chosen boundary curve is a path in that same
graph; its vertices are components of split Whitehead graphs. -/
theorem maximal_source (base:T) (nonempty:∀s:S,(B.core s).val.1.Nonempty)
    (s:S) (full:∀t:T,t∈(B.core s).val.1) (same:∀d,B.neighbor s d=B.core s) :
    ∃(w:S→ℕ) (g:Gluing B.ordinary.table w) (n:ℕ),0<n ∧ (∀t,Nat.card (B.ordinary.Occupied w t)=n) ∧
      (∀t (u:B.ordinary.Occupied w t),∃h:B.Edge w,h.1=(B.dir t).1 ∧
        if (B.dir t).2 then B.initial h=B.turnVertex u ∧ B.terminal g h=B.turnVertex (B.ordinary.step g t u)
        else B.terminal g h=B.turnVertex u ∧ B.initial h=B.turnVertex (B.ordinary.step g t u)) ∧
      ∀(x:S→ℕ) (_:Gluing B.ordinary.table x) (d:ℕ),0<d → (∀t,Nat.card (B.ordinary.Occupied x t)=d) →
        ((Nat.card (B.Edge x):ℚ)-Nat.card (B.V x))/d≤((Nat.card (B.Edge w):ℚ)-Nat.card (B.V w))/n := by
  classical
  let P:=B.ordinary
  have hits (j:S) : ∃t:T,0<P.table.turns j t := by
    obtain ⟨t,ht⟩ := nonempty j
    exact ⟨t,by simp [P,ordinary,Pattern.table,ht]⟩
  have card (x:S→ℕ) (t:T) := Nat.card_congr (P.incidencesEquivOccupied x t)
  have counts (x:S→ℕ) (t:T) : Fintype.card (Incidences x (fun j=>P.table.turns j t))=Nat.card (P.Occupied x t) := by
    rw [←card,Nat.card_eq_fintype_card]
  obtain ⟨w,g,n,hn,deg,wins⟩:=maximal_gluing P.table base B.rankWeight hits (P.rose_seed base s full same)
  refine ⟨w,g,n,hn,fun t=>(counts w t).symm.trans (deg t),B.traverses g,?_⟩
  intro x gx d hd dx
  simpa only [B.rank_count] using wins x gx d hd (fun t=>(counts x t).trans (dx t))

end SplitPattern
end WellNestedWordProblem.GraphPair
#print axioms WellNestedWordProblem.GraphPair.SplitPattern.maximal_source
